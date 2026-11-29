module

public import FourMark.Proof.CertDefs
public import FourMark.Proof.X4C0
public import FourMark.Proof.X4C124
public import FourMark.Proof.X4C6
public import FourMark.Proof.X4C7
public import FourMark.Proof.X4C77
public import FourMark.Proof.X4C79
public import FourMark.Proof.X4C81
public import FourMark.Proof.X4C89

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace EightCert
theorem x4 (g0 g1 g2 g3 g4 g5 g6 : Int) (p0 : g0 > 0) (p1 : g1 > 0) (p2 : g2 > 0) (p3 : g3 > 0) (p4 : g4 > 0) (p5 : g5 > 0) (p6 : g6 > 0) (h : Failure g0 g1 g2 g3 g4 g5 g6) (e0 : g0 = g2) : Exceptional g0 g1 g2 g3 g4 g5 g6 := by
  rcases h.c1 with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1
  · exact x4c0 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · omega
  · exact x4c6 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x4c7 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · omega
  · exact x4c77 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x4c79 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x4c81 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x4c89 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x4c124 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
end EightCert
