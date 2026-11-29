module

public import FourMark.Proof.CertDefs
public import FourMark.Proof.X3C100
public import FourMark.Proof.X3C21
public import FourMark.Proof.X3C24
public import FourMark.Proof.X3C33
public import FourMark.Proof.X3C49
public import FourMark.Proof.X3C69
public import FourMark.Proof.X3C71
public import FourMark.Proof.X3C72

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace EightCert
theorem x3 (g0 g1 g2 g3 g4 g5 g6 : Int) (p0 : g0 > 0) (p1 : g1 > 0) (p2 : g2 > 0) (p3 : g3 > 0) (p4 : g4 > 0) (p5 : g5 > 0) (p6 : g6 > 0) (h : Failure g0 g1 g2 g3 g4 g5 g6) (e0 : g1 = g2) : Exceptional g0 g1 g2 g3 g4 g5 g6 := by
  rcases h.c25 with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1
  · omega
  · omega
  · exact x3c21 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x3c24 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x3c33 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x3c49 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x3c69 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x3c71 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x3c72 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x3c100 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
end EightCert
