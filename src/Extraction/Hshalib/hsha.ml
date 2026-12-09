(* SHA-256 of a byte list (entries in [0, 255], as zarith integers) by HACL*'s verified implementation.
   The target of the extraction of ExecHash.sha256 (Extract.v). Raises Invalid_argument on a non-byte entry. *)
let hash (m : Z.t list) : Z.t list =
  let b = Bytes.create (List.length m) in
  List.iteri (fun i z ->
      if Z.sign z < 0 || Z.gt z (Z.of_int 255) then invalid_arg "sha256: not a byte"
      else Bytes.unsafe_set b i (Char.unsafe_chr (Z.to_int z))) m;
  let d = Hacl_star.Hacl.SHA2_256.hash b in
  List.init 32 (fun i -> Z.of_int (Char.code (Bytes.get d i)))

(* SHA-256 of pre ++ flat_map ser_base l (ExecHash.sha256_ser), the target of its extraction. pre is a byte
   list as for hash. Each x in l becomes the 10 bytes of ExecHash.be_bytes 10 x, most significant first:
   the byte j places from the end is floor(x / 256^j) mod 256, which is bits 8j .. 8j+7 of x in two's
   complement (Z.extract), for every x; so no range check is needed. The bytes are written into the
   buffer directly instead of building one list cell per byte. *)
let hash_ser (pre : Z.t list) (l : Z.t list) : Z.t list =
  let np = List.length pre in
  let b = Bytes.create (np + 10 * List.length l) in
  List.iteri (fun i z ->
      if Z.sign z < 0 || Z.gt z (Z.of_int 255) then invalid_arg "sha256: not a byte"
      else Bytes.unsafe_set b i (Char.unsafe_chr (Z.to_int z))) pre;
  List.iteri (fun i x ->
      let pos = np + 10 * i in
      let lo = Z.to_int (Z.extract x 0 48) and hi = Z.to_int (Z.extract x 48 32) in
      for j = 0 to 5 do Bytes.unsafe_set b (pos + 9 - j) (Char.unsafe_chr ((lo lsr (8 * j)) land 255)) done;
      for j = 6 to 9 do Bytes.unsafe_set b (pos + 9 - j) (Char.unsafe_chr ((hi lsr (8 * (j - 6))) land 255)) done) l;
  let d = Hacl_star.Hacl.SHA2_256.hash b in
  List.init 32 (fun i -> Z.of_int (Char.code (Bytes.get d i)))
