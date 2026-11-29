module

public import FourMark.Proof.CertDefs
public import FourMark.Proof.X83C114
public import FourMark.Proof.X83C17
public import FourMark.Proof.X83C39
public import FourMark.Proof.X83C40
public import FourMark.Proof.X83C41
public import FourMark.Proof.X83C5
public import FourMark.Proof.X83C53
public import FourMark.Proof.X83C55

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace EightCert
theorem x83 (g0 g1 g2 g3 g4 g5 g6 : Int) (p0 : g0 > 0) (p1 : g1 > 0) (p2 : g2 > 0) (p3 : g3 > 0) (p4 : g4 > 0) (p5 : g5 > 0) (p6 : g6 > 0) (h : Failure g0 g1 g2 g3 g4 g5 g6) (e0 : g4 = g5) : Exceptional g0 g1 g2 g3 g4 g5 g6 := by
  rcases h.c11 with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1
  · exact x83c5 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x83c17 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x83c39 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x83c40 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x83c41 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x83c53 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x83c55 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · omega
  · omega
  · exact x83c114 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
end EightCert
