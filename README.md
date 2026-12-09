# fp-mixnet: field-projection mixnet proofs for BGV

## What this repository does

A mixnet takes a list of encrypted ballots, shuffles and re-encrypts them, and finally decrypts them,
so that no one can link an output ballot to its voter. Each mix server must prove that it did its job
honestly. This repository contains two such proofs for the BGV lattice encryption scheme, in the
setting of Aranha, Baum, Gjosteen and Silde (CCS 2023):

- a **proof of shuffle**: the output ciphertexts are a permutation of the input ciphertexts,
  re-randomised with small noise;
- a **proof of correct partial decryption**: a decryption server applied its registered key share,
  with flooding noise inside a stated bound.

Both proofs are zero-knowledge, non-interactive and hash-based: they are sound in the (quantum)
random-oracle model and need no lattice assumption themselves. The idea, written up in
`paper/main.tex` and `docs/SPEC.md`, is to project the Z_q-linear mixnet relation into an extension
field GF(q^2) and prove it with sumchecks and a Reed-Solomon commitment.

The repository has three parts:

1. **A Rocq formalisation** (`src/`). It proves knowledge soundness of both proofs (Theorems 5.2 and
   7.1 of the paper), zero knowledge of both proofs (Theorem 5.3 and the zero-knowledge part of 7.1, honest verifier, field
   level), and that the executable verifiers and provers written in Rocq meet those statements. The audit checks that 386 main
   theorems use no axioms. `THEOREMS.md` lists every theorem and says exactly what it does and does not
   cover.
2. **Executables extracted from Rocq** (`src/Extraction`, `src/Executable`). They are a prover and a
   verifier for the shuffle proof, and a prover and a verifier for the decryption proof. They read and write the same
   files as the unverified implementations.
3. **Unverified implementations** (`Unverified/`). A Python reference (prover, verifier, simulator,
   tests) and a fast C++ prover and verifier for the shuffle proof, byte-compatible with each other
   and with the extracted Rocq code.

Not for production use: see `Handoff.md` section 6, tasks H1 to H5.

## Layout

The layout follows SigmaProtocol: generic code, instances, extraction, executables, and the
unverified code kept apart.

| Path | What it is |
| --- | --- |
| `src/Algebra`, `src/Utility` | general libraries (copied from SigmaProtocol) |
| `src/Crypto` | the generic theory, over any field: sumcheck, masks, Reed-Solomon opening, the row layouts, soundness and zero knowledge |
| `src/Examples` | instances at GF(q^2): the concrete field, the executable verifiers and prover (`Exec*.v`), zero knowledge for the shuffle proof's layout |
| `src/Extraction` | one directory per extracted OCaml library, each with its `Extraction.v` (`Fpexeclib`: verifiers; `Fpprovelib`: provers), and `Hshalib`, the binding to HACL*'s SHA-256 |
| `src/Executable` | the OCaml drivers, one directory each with `main.ml`: `Fpverify`, `Fpdecverify`, `Fpprove`, `Fpdecprove`, `Fpcheck` |
| `audit/`, `audit.sh` | the axiom audit |
| `THEOREMS.md`, `src/README.md` | theorem index; Rocq layout and conventions |
| `Unverified/fp_core.py` | field GF(q^2), transcript, masked sumcheck, commitment, zero-knowledge opening, simulator |
| `Unverified/mix_proof.py` | shuffle proof: prover, verifier, simulator, byte format, tests |
| `Unverified/dec_proof.py` | decryption proof: prover, verifier, simulator, byte format, tests |
| `Unverified/mixnative.cpp` | native provers and verifiers for the shuffle proof and the decryption proof |
| `Unverified/cross_check.py` | Python and C++ must accept each other's proofs; with `FP_ROCQ=1`, also the extracted verifiers |
| `Unverified/cross_field.py`, `Unverified/cross_prove.py` | the extracted Rocq code against the Python reference |
| `Unverified/size_tables.py`, `Unverified/expected.json` | proof sizes from the exact size models; recorded sizes checked by `run_all.sh` |
| `Unverified/opening_estimates.py`, `Unverified/variant_sizes.py` | ESTIMATES of other openings; not implemented |
| `Unverified/toy_example.py`, `docs/TOY_EXAMPLE.md` | worked example: 2 ballots, N = 4, q = 7681, every message traced |
| `docs/SPEC.md` | protocols, theorems, proofs, hashing layout and wire formats |
| `Handoff.md` | state of the project, open tasks, verified and unverified claims |
| `paper/` | `main.tex` (draft paper), `tutorial.tex` (step-by-step tutorial) |
| `results/` | test logs (`baseline-*`: from the machine this was developed on) |

## Requirements

For the Rocq part and the extracted OCaml code:

- OCaml 5.3 or newer (the extraction uses `List.take` from the OCaml 5.3 standard library);
- Rocq 9.2 and dune 3.23 or newer;
- the opam packages `rocq-prover` (or `rocq-core` and `rocq-stdlib`), `rocq-coqprime`,
  `rocq-bignums`, `zarith` and `hacl-star`.

With opam, in a fresh switch:

    opam switch create fp-mixnet ocaml-base-compiler.5.4.1
    eval $(opam env --switch=fp-mixnet)
    opam repo add rocq-released https://rocq-prover.org/opam/released
    opam install dune rocq-prover rocq-coqprime rocq-bignums zarith hacl-star

All of these must be in the *same* switch, and that switch must be the active one when you run
`dune`. If `dune build` says `Library "hacl-star" not found` or `Theory "Coqprime" has not been found`,
the active switch lacks these packages: check with `opam switch show`, or prefix the commands with
`opam exec --switch=NAME --`.

For the unverified part: Python 3.9 or newer (standard library only) and a C++20 compiler with
`__int128`. The OpenSSL headers are optional; without them the C++ code uses a slower built-in SHA-256.
The examples below use the Python code only to make test inputs (instances and witnesses).

## From Rocq to OCaml: extraction

All commands run from the repository root.

### One command

    dune build

This does four things, in order:

1. it compiles the Rocq development in `src/` (all proofs are checked);
2. it runs the two extraction files, which write OCaml source;
3. it compiles that OCaml source into two libraries;
4. it links the five executables against them.

The first build checks every proof and takes a while; later builds only redo what changed. Deprecation warnings
from the Rocq standard library are expected. The build has succeeded if it prints no line starting
with `Error`.

### What is extracted, and where it goes

Extraction is driven by two Rocq files. Each ends with one `Extraction "file.ml" ...` command that
names the functions to extract; Rocq then writes those functions and everything they depend on.

| Extraction file | Writes (under `_build/default/`) | Main functions | OCaml library |
| --- | --- | --- | --- |
| `src/Extraction/Fpexeclib/Extraction.v` | `src/Extraction/Fpexeclib/fpexec.ml`, `.mli` | `xmix_verify`, `xdec_verify`, `xdec_verify_bytes`, field arithmetic, transcript, Merkle and sumcheck pieces | `fpexeclib` |
| `src/Extraction/Fpprovelib/Extraction.v` | `src/Extraction/Fpprovelib/fpprove_core.ml`, `.mli` | `xmix_prove`, `xdec_prove`, and the verifiers again | `fpprovelib` |

The Rocq definitions of these functions are in `src/Examples/Exec*.v`: `ExecVerify.v`
(`xmix_verify`), `ExecDec.v` (`xdec_verify`), `ExecProve.v` (`xmix_prove`), `ExecDecProve.v`
(`xdec_prove`).

The generated files are not checked in. They are build products: about 9,000 lines each, written
into `_build/` and overwritten by every build. To produce and read them without building the
executables:

    dune build src/Extraction/Fpexeclib/fpexec.ml src/Extraction/Fpprovelib/fpprove_core.ml
    less _build/default/src/Extraction/Fpexeclib/fpexec.mli        # the signatures
    grep -n '^let xmix_verify' _build/default/src/Extraction/Fpexeclib/fpexec.ml

The rule that connects the pieces is in `src/Extraction/dune`: a `rocq.extraction` stanza names the
extraction file and the `.ml`/`.mli` it writes, and a `library` stanza compiles them.

### What the extraction replaces

Extraction does not translate everything literally. The two `Extraction.v` files map some Rocq
definitions to existing OCaml code. These mappings are trusted, not proven:

- Rocq `Z` becomes zarith's arbitrary-precision integers and `nat` becomes OCaml `int`
  (`ExtrOcamlZBigInt`, `ExtrOcamlNatInt`); bit operations on `Z` and arithmetic on `nat` go to zarith
  and to native `int`.
- A few list functions (`map`, `app`, `seq`, `firstn`, `fold_right`, ...) become the OCaml standard
  library's versions, which do not overflow the stack on tables of millions of entries.
- `ExecHash.sha256` becomes HACL\*'s SHA-256 through the small wrapper
  `src/Extraction/Hshalib/hsha.ml`. The Rocq definition is extracted as well, as `sha256_spec`, and
  the two are compared in `Unverified/cross_field.py`.

To change what is extracted, add the name to the `Extraction "..."` line at the end of the relevant
`Extraction.v` and run `dune build` again.

### From the extracted code to executables

The extracted functions take numbers and lists, not files. Each executable is a hand-written OCaml
driver, `src/Executable/<Name>/main.ml`, that reads the command line and the files, computes the
code parameters and the transcript tag, and calls one extracted function. The drivers are not
verified.

| Executable | Calls | Purpose |
| --- | --- | --- |
| `Fpverify` | `xmix_verify` | verify a shuffle proof |
| `Fpprove` | `xmix_prove` | make a shuffle proof |
| `Fpdecverify` | `xdec_verify_bytes` | verify a decryption proof |
| `Fpdecprove` | `xdec_prove` | make a decryption proof |
| `Fpcheck` | the single pieces | line-based test driver |

After `dune build` they are at `_build/default/src/Executable/<Name>/main.exe`.

### Checking the build

    ./audit.sh             # the main theorems use no axioms (prints AUDIT OK and the count)

    ./run_all.sh smoke     # builds mixnative, native self-tests, size check (about 1 minute)
    ./run_all.sh           # + full Python test suites and the Python/C++ cross-check, both regimes
    ./run_all.sh bench     # + native benchmarks at 256, 1024, 4096 ballots

    FP_ROCQ=1 python3 Unverified/cross_check.py   # the extracted verifiers against Python and C++ proofs
    python3 Unverified/cross_field.py             # extracted pieces against the Python reference
    python3 Unverified/cross_prove.py             # the extracted shuffle prover against mix_prove, byte for byte
    python3 Unverified/cross_decprove.py          # the same for the extracted decryption prover

`./run_all.sh` builds `Unverified/mixnative`, which two of the examples below use.

## Running the extracted executables

In the examples below:

    X=_build/default/src/Executable

### A first run

This makes a shuffle of 16 ciphertexts, proves it with the prover extracted from Rocq, and checks
the proof with the verifier extracted from Rocq. Python is used only to make a random instance and
its witness, because there is no extracted instance generator.

    python3 -c "
    import sys; sys.path.insert(0, 'Unverified')
    from mix_proof import make_instance, inst_serialize
    from cross_prove import wit_serialize
    _bgv, _msgs, inst, wit = make_instance(16, 8, seed=1)        # tau = 16 ciphertexts, N = 8
    open('/tmp/my.inst', 'wb').write(inst_serialize(inst))
    open('/tmp/my.wit', 'wb').write(wit_serialize(wit, 8, 16))"

    $X/Fpprove/main.exe --text 8 16 64 256 24 /tmp/my.inst /tmp/my.wit /tmp/my.proof
    $X/Fpverify/main.exe 8 16 64 256 24 /tmp/my.inst /tmp/my.proof
    accept

The proof is about 119 kB. `head -8 /tmp/my.proof.txt` shows it as numbers. Flip any byte of
`/tmp/my.proof` or `/tmp/my.inst` and the verifier prints `reject`.

### Common parameters

Every command takes the public parameters as arguments. They are not stored in the files, so they must
be the ones the proof was made with:

- `N`: ring dimension (number of polynomial coefficients); `tau`: number of ciphertexts. Both are
  powers of two.
- `C1`, `C2`: row lengths of the big and the small committed matrix (powers of two).
- `qbits`: security level of the query phase (24 for quick tests, 128 for real use).
- For the decryption proof: `base` and `kdig`. The flooding noise is written as `kdig` digits in
  base `base`.

Two environment variables change the protocol and are bound into the transcript. Prover and verifier
must use the same values:

- `FP_PROX_DIV`: proximity regime, 3 (default) or 2;
- `FP_RATE_INV`: inverse code rate, 4 (default) or 2.

Exit codes: 0 means accepted (or success), 1 means rejected (or the prover gave up), 2 means a usage
error. The verifiers also print `accept` or `reject`. Run with the wrong number of arguments, each
executable prints its usage line.

### Fpprove: make a shuffle proof

    $X/Fpprove/main.exe [--text] N tau C1 C2 qbits INSTANCE WITNESS OUT [COINS]

- `INSTANCE`: the public key and the input and output ciphertexts (`mix_proof.py: inst_serialize`).
- `WITNESS`: the secret permutation and re-randomisers, in this driver's format (described at the
  top of `src/Executable/Fpprove/main.ml`; `cross_prove.py: wit_serialize` writes it).
- `OUT`: the proof, in the format of `mix_serialize`.
- `--text`: also write `OUT.txt`, the same proof as numbers: one labelled section per part (mask
  sums, sumcheck round messages, evaluations, mu, slot and proximity vectors, opened columns), with
  Z_q entries in decimal, a GF(q^2) element a + b·t as `a b`, and hashes and salts in hex. The text
  comes from decoding `OUT` with the verifier's extracted parser, so it shows exactly what a verifier
  reads. It is for reading only: the verifiers take the binary file.
- `COINS`: optional. Without it, the random coins are read from `/dev/urandom`. With it, the run
  replays the given coins, which is how `cross_prove.py` compares it with the Python prover byte for
  byte.

The prover is proven complete in `src/Examples/ExecComplete.v`: for a valid witness and any coins,
its proof is accepted.

### Fpverify: verify a shuffle proof

    $X/Fpverify/main.exe N tau C1 C2 qbits INSTANCE PROOF

`INSTANCE` and `PROOF` are as above. This is the same interface as `mixnative verify`, and the two
accept each other's proofs. A proof from the native prover, checked by the extracted verifier:

    Unverified/mixnative prove 8 16 64 256 24 7 /tmp/shuffle     # N tau C1 C2 qbits seed prefix
    $X/Fpverify/main.exe 8 16 64 256 24 /tmp/shuffle.inst /tmp/shuffle.proof
    accept

and the proof from the first run, checked by the native verifier:

    Unverified/mixnative verify 8 16 64 256 24 /tmp/my.inst /tmp/my.proof

### Fpdecprove: make a decryption proof

    $X/Fpdecprove/main.exe N tau base kdig C1 C2 qbits STATEMENT WITNESS OUT [COINS]

- `STATEMENT`: the public key share and the ciphertexts with their partial decryptions
  (`dec_proof.py: dec_stmt_serialize`).
- `WITNESS`: s, e and the flooding noise E_1..E_tau, every coefficient as 10 bytes mod q (described
  at the top of `src/Executable/Fpdecprove/main.ml`).
- `OUT`, `COINS`: as for `Fpprove`.

Example: Python makes a key share, 16 partial decryptions and the witness; the extracted prover
proves and the extracted verifier accepts:

    python3 -c "
    import sys, random; sys.path.insert(0, 'Unverified')
    import dec_proof as dp
    from fp_core import Q, ser_base
    par = dp.DecParams(8, 16, 2, 8, C1=64, qbits=24)              # N, tau, base, kdig
    rng = random.Random(1)
    a = [rng.randrange(Q) for _ in range(8)]
    s, e, b = dp.keyshare(a, rng)                                 # key share b = a s + p e
    us = [[rng.randrange(Q) for _ in range(8)] for _ in range(16)]
    E, ts = dp.partial_decrypt(par, s, us, rng)                   # t_i = s u_i + p E_i
    open('/tmp/dec.stmt', 'wb').write(dp.dec_stmt_serialize(dp.DecStatement(a, b, us, ts)))
    open('/tmp/dec.wit', 'wb').write(b''.join(ser_base(x % Q) for poly in [s, e] + list(E) for x in poly))
    print('C1 =', par.C1, ' C2 =', par.C2)"
    C1 = 64  C2 = 128
    $X/Fpdecprove/main.exe 8 16 2 8 64 128 24 /tmp/dec.stmt /tmp/dec.wit /tmp/dec.proof
    $X/Fpdecverify/main.exe 8 16 2 8 64 128 24 /tmp/dec.stmt /tmp/dec.proof
    accept

`DecParams` chooses `C2` when it is not given, so pass the value it prints. A wrong `C2` changes the
transcript, and the proof is rejected.

The prover is proven complete in `src/Examples/ExecDecComplete.v` (`xdec_complete`).

### Fpdecverify: verify a decryption proof

    $X/Fpdecverify/main.exe N tau base kdig C1 C2 qbits STATEMENT PROOF

`STATEMENT` is as above; `PROOF` is in the format of `dec_serialize`. Both formats are in
`docs/SPEC.md`, section 4. A proof from the native prover:

    Unverified/mixnative decprove 8 16 2 8 64 0 24 7 /tmp/ndec     # N tau base kdig C1 C2 qbits seed prefix
    $X/Fpdecverify/main.exe 8 16 2 8 64 128 24 /tmp/ndec.stmt /tmp/ndec.proof
    accept

(`C2 = 0` lets the native prover choose the default, 128 here; it prints the values it used.)

### Fpcheck: test driver for the extracted pieces

    $X/Fpcheck/main.exe

This reads one request per line on standard input and prints one answer per line. It exposes the
extracted field arithmetic, SHA-256, Merkle trees, the transcript, the claims, the sumcheck layer and
the opening checks. `Unverified/cross_field.py` uses it to compare each piece with the Python
reference. The list of requests is at the top of `src/Executable/Fpcheck/main.ml`. For example,
multiplication in GF(q^2) = Z_q[t]/(t^2 - 3) and SHA-256:

    printf 'mul 3 4 5 6\nsha 616263\n' | $X/Fpcheck/main.exe
    87 38
    ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad

The first answer is (3 + 4t)(5 + 6t) = 87 + 38t; the second is the SHA-256 of the bytes `abc`.

### What is verified and what is not

The algebra of the verifiers and the provers is proven in Rocq. Some pieces are only tested:

- the parsers, the Fiat-Shamir transcript and the Merkle checks of the extracted code;
- the OCaml drivers in `src/Executable`;
- the extraction itself and the replacements listed under "What the extraction replaces";
- HACL\*'s SHA-256, which the extracted code uses in place of the Rocq definition (the two are compared
  in `cross_field.py`).

Everything in `Unverified/` is tested, not proven. Details are in `THEOREMS.md` and in `Handoff.md`,
section 8.

## The unverified C++ prover and verifier

In `Unverified/` (`./run_all.sh` does this for you):

    c++ -O3 -march=native -std=c++20 -Wno-deprecated-declarations mixnative.cpp -lcrypto -o mixnative
    c++ -O3 -std=c++20 -DFP_PORTABLE_SHA256 mixnative.cpp -o mixnative     # without OpenSSL, slower
    ./mixnative prove 4096 1024 32768 1024 128 11     # N tau C1 C2 qbits seed [prefix|-] [store]
    ./mixnative verify N tau C1 C2 qbits INSTANCE PROOF
    ./mixnative decprove 4096 1024 4 28 0 0 128 11    # N tau base kdig C1 C2 qbits seed [prefix|-]  (0: default C1, C2)
    ./mixnative decverify N tau base kdig C1 C2 qbits STATEMENT PROOF

`FP_PROX_DIV=2` selects the unique-decoding proximity regime (fewer queries; relies on the
Reed-Solomon proximity-gap theorem, assumed in the Rocq proofs). The default, 3, relies only on an
elementary lemma, the line lemma, which is proven in Rocq (`Proximity.v: line_lemma`).
`FP_RATE_INV=2` selects code rate 1/2 instead of 1/4. It halves the encoding and hashing work, and
with `FP_PROX_DIV=2` it gives the default proof size at about 1.6 times the prover speed.
