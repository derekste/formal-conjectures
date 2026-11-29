module

public import FourMark.Proof.CertDefs
public import FourMark.Proof.X0C120
public import FourMark.Proof.X0C21
public import FourMark.Proof.X0C22
public import FourMark.Proof.X0C23
public import FourMark.Proof.X0C65
public import FourMark.Proof.X0C67
public import FourMark.Proof.X0C69
public import FourMark.Proof.X0C89

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace EightCert
theorem x0 (g0 g1 g2 g3 g4 g5 g6 : Int) (p0 : g0 > 0) (p1 : g1 > 0) (p2 : g2 > 0) (p3 : g3 > 0) (p4 : g4 > 0) (p5 : g5 > 0) (p6 : g6 > 0) (h : Failure g0 g1 g2 g3 g4 g5 g6) (e0 : g0 = g1) : Exceptional g0 g1 g2 g3 g4 g5 g6 := by
  rcases h.c5 with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1
  · omega
  · omega
  · exact x0c21 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x0c22 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x0c23 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x0c65 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x0c67 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x0c69 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x0c89 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x0c120 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
end EightCert
