import CertDefs
import X87C0
import X87C124
import X87C5
import X87C6
import X87C7
import X87C77
import X87C79
import X87C8
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace EightCert
theorem x87 (g0 g1 g2 g3 g4 g5 g6 : Int) (p0 : g0 > 0) (p1 : g1 > 0) (p2 : g2 > 0) (p3 : g3 > 0) (p4 : g4 > 0) (p5 : g5 > 0) (p6 : g6 > 0) (h : Failure g0 g1 g2 g3 g4 g5 g6) (e0 : g4 + g5 = g6) : Exceptional g0 g1 g2 g3 g4 g5 g6 := by
  rcases h.c1 with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1
  · exact x87c0 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x87c5 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x87c6 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x87c7 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x87c8 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x87c77 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · exact x87c79 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
  · omega
  · omega
  · exact x87c124 g0 g1 g2 g3 g4 g5 g6 p0 p1 p2 p3 p4 p5 p6 h e0 e1
end EightCert
