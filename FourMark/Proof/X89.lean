module

public import FourMark.Proof.CertDefs
public import FourMark.Proof.X89C0
public import FourMark.Proof.X89C10
public import FourMark.Proof.X89C11
public import FourMark.Proof.X89C12
public import FourMark.Proof.X89C123
public import FourMark.Proof.X89C73
public import FourMark.Proof.X89C75
public import FourMark.Proof.X89C9

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace EightCert
theorem x89 (g0 g1 g2 g3 g4 g5 g6 : Int) (p0 : g0 > 0) (p1 : g1 > 0) (p2 : g2 > 0) (p3 : g3 > 0) (p4 : g4 > 0) (p5 : g5 > 0) (p6 : g6 > 0) (h : Failure g0 g1 g2 g3 g4 g5 g6) (e0 : g5 = g6) : Exceptional g0 g1 g2 g3 g4 g5 g6 := by
  rcases h.c2 with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1
  · exact x89c0 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x89c9 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x89c10 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x89c11 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x89c12 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x89c73 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x89c75 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · omega
  · omega
  · exact x89c123 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
end EightCert
