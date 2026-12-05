(* Optional batch-checking session.  Normal editing opens Lemmon_Fitch.thy directly
   from HOL, so no Lemmon_Fitch heap is selected and every theory stays editable. *)

session Lemmon_Fitch = HOL +
  options [document = false]
  sessions "HOL-Library"
  theories
    Lemmon_Fitch
  export_files (in "generated") [2] "*:code/**"

(* Proofs from lemmon-checker, exported by proof-export/, and what follows from them. *)
session Lemmon_Fitch_Examples in "proof-export/examples" = Lemmon_Fitch +
  options [document = false, timeout = 900]
  theories
    ProofSqrt2
    Sqrt2
