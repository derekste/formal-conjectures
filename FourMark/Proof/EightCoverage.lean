module

public import FourMark.Proof.CertDefs
public import FourMark.Proof.X0
public import FourMark.Proof.X1
public import FourMark.Proof.X125
public import FourMark.Proof.X2
public import FourMark.Proof.X3
public import FourMark.Proof.X4
public import FourMark.Proof.X83
public import FourMark.Proof.X85
public import FourMark.Proof.X87
public import FourMark.Proof.X89

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace EightCert
theorem eightcoverage (g0 g1 g2 g3 g4 g5 g6 : Int) (p0 : g0 > 0) (p1 : g1 > 0) (p2 : g2 > 0) (p3 : g3 > 0) (p4 : g4 > 0) (p5 : g5 > 0) (p6 : g6 > 0) (h : Failure g0 g1 g2 g3 g4 g5 g6)  : Exceptional g0 g1 g2 g3 g4 g5 g6 := by
  rcases h.c0 with e0 | e0 | e0 | e0 | e0 | e0 | e0 | e0 | e0 | e0
  · exact x0 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0
  · exact x1 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0
  · exact x2 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0
  · exact x3 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0
  · exact x4 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0
  · exact x83 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0
  · exact x85 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0
  · exact x87 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0
  · exact x89 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0
  · exact x125 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0
end EightCert
