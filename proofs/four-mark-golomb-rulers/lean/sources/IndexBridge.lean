import IndexAPI
import SevenPoints
import NinePoints
import TwelvePoints

/-! The finite base cases stated for arbitrary finite sets of natural numbers. -/

namespace FourMarkProof

open FourMarks Arxiv.«1405.4535»

theorem pack_seven (A : Finset ℕ) (hA : A.card = 7) : HasDGRIn 1 4 A :=
  pack_from witness7 A hA

theorem pack_nine (A : Finset ℕ) (hA : A.card = 9) : HasDGRIn 2 4 A :=
  pack_from witness9 A hA

end FourMarkProof
