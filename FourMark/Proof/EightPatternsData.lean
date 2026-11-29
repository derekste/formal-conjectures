module

public import FourMark.Proof.Interface

@[expose] public section

namespace EightPatterns
def templates : List (Fin 8 → Nat) :=
  [(fun i : Fin 8 => ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 1, 2, 3, 4, 5, 7, 8] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 1, 3, 4, 5, 6, 7, 8] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 1, 3, 4, 5, 6, 7, 9] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 1, 3, 5, 6, 7, 8, 11] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 2, 3, 4, 5, 6, 8, 9] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 2, 4, 5, 6, 7, 8, 12] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 2, 4, 5, 6, 8, 10, 12] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 2, 4, 5, 6, 8, 12, 14] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 2, 4, 6, 7, 8, 10, 12] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 2, 6, 8, 9, 10, 12, 14] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 3, 4, 5, 6, 8, 10, 11] : List Nat)[i.val]!),
   (fun i : Fin 8 => ([0, 4, 5, 6, 7, 8, 10, 12] : List Nat)[i.val]!)]
end EightPatterns
