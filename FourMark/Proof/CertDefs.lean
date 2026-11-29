module

public import Std

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace EightCert

structure Failure (g0 g1 g2 g3 g4 g5 g6 : Int) : Prop where
  c0 : g0 = g1 ∨ g0 = g1 + g2 ∨ g0 + g1 = g2 ∨ g1 = g2 ∨ g0 = g2 ∨ g4 = g5 ∨ g4 = g5 + g6 ∨ g4 + g5 = g6 ∨ g5 = g6 ∨ g4 = g6
  c1 : g0 = g1 ∨ g0 = g1 + g2 + g3 ∨ g0 + g1 = g2 + g3 ∨ g1 = g2 + g3 ∨ g0 = g2 + g3 ∨ g3 + g4 = g5 ∨ g3 + g4 = g5 + g6 ∨ g3 + g4 + g5 = g6 ∨ g5 = g6 ∨ g3 + g4 = g6
  c2 : g0 = g1 ∨ g0 = g1 + g2 + g3 + g4 ∨ g0 + g1 = g2 + g3 + g4 ∨ g1 = g2 + g3 + g4 ∨ g0 = g2 + g3 + g4 ∨ g3 = g4 + g5 ∨ g3 = g4 + g5 + g6 ∨ g3 + g4 + g5 = g6 ∨ g4 + g5 = g6 ∨ g3 = g6
  c3 : g0 = g1 ∨ g0 = g1 + g2 + g3 + g4 + g5 ∨ g0 + g1 = g2 + g3 + g4 + g5 ∨ g1 = g2 + g3 + g4 + g5 ∨ g0 = g2 + g3 + g4 + g5 ∨ g3 = g4 ∨ g3 = g4 + g5 + g6 ∨ g3 + g4 = g5 + g6 ∨ g4 = g5 + g6 ∨ g3 = g5 + g6
  c4 : g0 = g1 ∨ g0 = g1 + g2 + g3 + g4 + g5 + g6 ∨ g0 + g1 = g2 + g3 + g4 + g5 + g6 ∨ g1 = g2 + g3 + g4 + g5 + g6 ∨ g0 = g2 + g3 + g4 + g5 + g6 ∨ g3 = g4 ∨ g3 = g4 + g5 ∨ g3 + g4 = g5 ∨ g4 = g5 ∨ g3 = g5
  c5 : g0 = g1 + g2 ∨ g0 = g1 + g2 + g3 ∨ g0 + g1 + g2 = g3 ∨ g1 + g2 = g3 ∨ g0 = g3 ∨ g2 + g3 + g4 = g5 ∨ g2 + g3 + g4 = g5 + g6 ∨ g2 + g3 + g4 + g5 = g6 ∨ g5 = g6 ∨ g2 + g3 + g4 = g6
  c6 : g0 = g1 + g2 ∨ g0 = g1 + g2 + g3 + g4 ∨ g0 + g1 + g2 = g3 + g4 ∨ g1 + g2 = g3 + g4 ∨ g0 = g3 + g4 ∨ g2 + g3 = g4 + g5 ∨ g2 + g3 = g4 + g5 + g6 ∨ g2 + g3 + g4 + g5 = g6 ∨ g4 + g5 = g6 ∨ g2 + g3 = g6
  c7 : g0 = g1 + g2 ∨ g0 = g1 + g2 + g3 + g4 + g5 ∨ g0 + g1 + g2 = g3 + g4 + g5 ∨ g1 + g2 = g3 + g4 + g5 ∨ g0 = g3 + g4 + g5 ∨ g2 + g3 = g4 ∨ g2 + g3 = g4 + g5 + g6 ∨ g2 + g3 + g4 = g5 + g6 ∨ g4 = g5 + g6 ∨ g2 + g3 = g5 + g6
  c8 : g0 = g1 + g2 ∨ g0 = g1 + g2 + g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 = g3 + g4 + g5 + g6 ∨ g1 + g2 = g3 + g4 + g5 + g6 ∨ g0 = g3 + g4 + g5 + g6 ∨ g2 + g3 = g4 ∨ g2 + g3 = g4 + g5 ∨ g2 + g3 + g4 = g5 ∨ g4 = g5 ∨ g2 + g3 = g5
  c9 : g0 = g1 + g2 + g3 ∨ g0 = g1 + g2 + g3 + g4 ∨ g0 + g1 + g2 + g3 = g4 ∨ g1 + g2 + g3 = g4 ∨ g0 = g4 ∨ g2 = g3 + g4 + g5 ∨ g2 = g3 + g4 + g5 + g6 ∨ g2 + g3 + g4 + g5 = g6 ∨ g3 + g4 + g5 = g6 ∨ g2 = g6
  c10 : g0 = g1 + g2 + g3 ∨ g0 = g1 + g2 + g3 + g4 + g5 ∨ g0 + g1 + g2 + g3 = g4 + g5 ∨ g1 + g2 + g3 = g4 + g5 ∨ g0 = g4 + g5 ∨ g2 = g3 + g4 ∨ g2 = g3 + g4 + g5 + g6 ∨ g2 + g3 + g4 = g5 + g6 ∨ g3 + g4 = g5 + g6 ∨ g2 = g5 + g6
  c11 : g0 = g1 + g2 + g3 ∨ g0 = g1 + g2 + g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 + g3 = g4 + g5 + g6 ∨ g1 + g2 + g3 = g4 + g5 + g6 ∨ g0 = g4 + g5 + g6 ∨ g2 = g3 + g4 ∨ g2 = g3 + g4 + g5 ∨ g2 + g3 + g4 = g5 ∨ g3 + g4 = g5 ∨ g2 = g5
  c12 : g0 = g1 + g2 + g3 + g4 ∨ g0 = g1 + g2 + g3 + g4 + g5 ∨ g0 + g1 + g2 + g3 + g4 = g5 ∨ g1 + g2 + g3 + g4 = g5 ∨ g0 = g5 ∨ g2 = g3 ∨ g2 = g3 + g4 + g5 + g6 ∨ g2 + g3 = g4 + g5 + g6 ∨ g3 = g4 + g5 + g6 ∨ g2 = g4 + g5 + g6
  c13 : g0 = g1 + g2 + g3 + g4 ∨ g0 = g1 + g2 + g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 + g3 + g4 = g5 + g6 ∨ g1 + g2 + g3 + g4 = g5 + g6 ∨ g0 = g5 + g6 ∨ g2 = g3 ∨ g2 = g3 + g4 + g5 ∨ g2 + g3 = g4 + g5 ∨ g3 = g4 + g5 ∨ g2 = g4 + g5
  c14 : g0 = g1 + g2 + g3 + g4 + g5 ∨ g0 = g1 + g2 + g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 + g3 + g4 + g5 = g6 ∨ g1 + g2 + g3 + g4 + g5 = g6 ∨ g0 = g6 ∨ g2 = g3 ∨ g2 = g3 + g4 ∨ g2 + g3 = g4 ∨ g3 = g4 ∨ g2 = g4
  c15 : g0 + g1 = g2 ∨ g0 + g1 = g2 + g3 ∨ g0 + g1 + g2 = g3 ∨ g1 + g2 + g3 + g4 = g5 ∨ g1 + g2 + g3 + g4 = g5 + g6 ∨ g1 + g2 + g3 + g4 + g5 = g6 ∨ g2 = g3 ∨ g0 + g1 = g3 ∨ g5 = g6 ∨ g1 + g2 + g3 + g4 = g6
  c16 : g0 + g1 = g2 ∨ g0 + g1 = g2 + g3 + g4 ∨ g0 + g1 + g2 = g3 + g4 ∨ g1 + g2 + g3 = g4 + g5 ∨ g1 + g2 + g3 = g4 + g5 + g6 ∨ g1 + g2 + g3 + g4 + g5 = g6 ∨ g2 = g3 + g4 ∨ g0 + g1 = g3 + g4 ∨ g4 + g5 = g6 ∨ g1 + g2 + g3 = g6
  c17 : g0 + g1 = g2 ∨ g0 + g1 = g2 + g3 + g4 + g5 ∨ g0 + g1 + g2 = g3 + g4 + g5 ∨ g1 + g2 + g3 = g4 ∨ g1 + g2 + g3 = g4 + g5 + g6 ∨ g1 + g2 + g3 + g4 = g5 + g6 ∨ g2 = g3 + g4 + g5 ∨ g0 + g1 = g3 + g4 + g5 ∨ g4 = g5 + g6 ∨ g1 + g2 + g3 = g5 + g6
  c18 : g0 + g1 = g2 ∨ g0 + g1 = g2 + g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 = g3 + g4 + g5 + g6 ∨ g1 + g2 + g3 = g4 ∨ g1 + g2 + g3 = g4 + g5 ∨ g1 + g2 + g3 + g4 = g5 ∨ g2 = g3 + g4 + g5 + g6 ∨ g0 + g1 = g3 + g4 + g5 + g6 ∨ g4 = g5 ∨ g1 + g2 + g3 = g5
  c19 : g0 + g1 = g2 + g3 ∨ g0 + g1 = g2 + g3 + g4 ∨ g1 + g2 = g3 + g4 + g5 ∨ g1 + g2 = g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 + g3 = g4 ∨ g1 + g2 + g3 + g4 + g5 = g6 ∨ g2 + g3 = g4 ∨ g0 + g1 = g4 ∨ g3 + g4 + g5 = g6 ∨ g1 + g2 = g6
  c20 : g0 + g1 = g2 + g3 ∨ g0 + g1 = g2 + g3 + g4 + g5 ∨ g1 + g2 = g3 + g4 ∨ g1 + g2 = g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 + g3 = g4 + g5 ∨ g1 + g2 + g3 + g4 = g5 + g6 ∨ g2 + g3 = g4 + g5 ∨ g0 + g1 = g4 + g5 ∨ g3 + g4 = g5 + g6 ∨ g1 + g2 = g5 + g6
  c21 : g0 + g1 = g2 + g3 ∨ g0 + g1 = g2 + g3 + g4 + g5 + g6 ∨ g1 + g2 = g3 + g4 ∨ g1 + g2 = g3 + g4 + g5 ∨ g0 + g1 + g2 + g3 = g4 + g5 + g6 ∨ g1 + g2 + g3 + g4 = g5 ∨ g2 + g3 = g4 + g5 + g6 ∨ g0 + g1 = g4 + g5 + g6 ∨ g3 + g4 = g5 ∨ g1 + g2 = g5
  c22 : g0 + g1 = g2 + g3 + g4 ∨ g0 + g1 = g2 + g3 + g4 + g5 ∨ g1 + g2 = g3 ∨ g1 + g2 = g3 + g4 + g5 + g6 ∨ g1 + g2 + g3 = g4 + g5 + g6 ∨ g0 + g1 + g2 + g3 + g4 = g5 ∨ g2 + g3 + g4 = g5 ∨ g0 + g1 = g5 ∨ g3 = g4 + g5 + g6 ∨ g1 + g2 = g4 + g5 + g6
  c23 : g0 + g1 = g2 + g3 + g4 ∨ g0 + g1 = g2 + g3 + g4 + g5 + g6 ∨ g1 + g2 = g3 ∨ g1 + g2 = g3 + g4 + g5 ∨ g1 + g2 + g3 = g4 + g5 ∨ g0 + g1 + g2 + g3 + g4 = g5 + g6 ∨ g2 + g3 + g4 = g5 + g6 ∨ g0 + g1 = g5 + g6 ∨ g3 = g4 + g5 ∨ g1 + g2 = g4 + g5
  c24 : g0 + g1 = g2 + g3 + g4 + g5 ∨ g0 + g1 = g2 + g3 + g4 + g5 + g6 ∨ g1 + g2 = g3 ∨ g1 + g2 = g3 + g4 ∨ g1 + g2 + g3 = g4 ∨ g0 + g1 + g2 + g3 + g4 + g5 = g6 ∨ g2 + g3 + g4 + g5 = g6 ∨ g0 + g1 = g6 ∨ g3 = g4 ∨ g1 + g2 = g4
  c25 : g1 = g2 + g3 + g4 + g5 ∨ g1 = g2 + g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 = g3 ∨ g0 + g1 + g2 = g3 + g4 ∨ g0 + g1 + g2 + g3 = g4 ∨ g1 + g2 + g3 + g4 + g5 = g6 ∨ g2 + g3 + g4 + g5 = g6 ∨ g3 = g4 ∨ g0 + g1 + g2 = g4 ∨ g1 = g6
  c26 : g1 = g2 + g3 + g4 ∨ g1 = g2 + g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 = g3 ∨ g0 + g1 + g2 = g3 + g4 + g5 ∨ g0 + g1 + g2 + g3 = g4 + g5 ∨ g1 + g2 + g3 + g4 = g5 + g6 ∨ g2 + g3 + g4 = g5 + g6 ∨ g3 = g4 + g5 ∨ g0 + g1 + g2 = g4 + g5 ∨ g1 = g5 + g6
  c27 : g1 = g2 + g3 + g4 ∨ g1 = g2 + g3 + g4 + g5 ∨ g0 + g1 + g2 = g3 ∨ g0 + g1 + g2 = g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 + g3 = g4 + g5 + g6 ∨ g1 + g2 + g3 + g4 = g5 ∨ g2 + g3 + g4 = g5 ∨ g3 = g4 + g5 + g6 ∨ g0 + g1 + g2 = g4 + g5 + g6 ∨ g1 = g5
  c28 : g1 = g2 + g3 ∨ g1 = g2 + g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 = g3 + g4 ∨ g0 + g1 + g2 = g3 + g4 + g5 ∨ g1 + g2 + g3 = g4 + g5 + g6 ∨ g0 + g1 + g2 + g3 + g4 = g5 ∨ g2 + g3 = g4 + g5 + g6 ∨ g3 + g4 = g5 ∨ g0 + g1 + g2 = g5 ∨ g1 = g4 + g5 + g6
  c29 : g1 = g2 + g3 ∨ g1 = g2 + g3 + g4 + g5 ∨ g0 + g1 + g2 = g3 + g4 ∨ g0 + g1 + g2 = g3 + g4 + g5 + g6 ∨ g1 + g2 + g3 = g4 + g5 ∨ g0 + g1 + g2 + g3 + g4 = g5 + g6 ∨ g2 + g3 = g4 + g5 ∨ g3 + g4 = g5 + g6 ∨ g0 + g1 + g2 = g5 + g6 ∨ g1 = g4 + g5
  c30 : g1 = g2 + g3 ∨ g1 = g2 + g3 + g4 ∨ g0 + g1 + g2 = g3 + g4 + g5 ∨ g0 + g1 + g2 = g3 + g4 + g5 + g6 ∨ g1 + g2 + g3 = g4 ∨ g0 + g1 + g2 + g3 + g4 + g5 = g6 ∨ g2 + g3 = g4 ∨ g3 + g4 + g5 = g6 ∨ g0 + g1 + g2 = g6 ∨ g1 = g4
  c31 : g1 = g2 ∨ g1 = g2 + g3 + g4 + g5 + g6 ∨ g1 + g2 = g3 + g4 + g5 + g6 ∨ g0 + g1 + g2 + g3 = g4 ∨ g0 + g1 + g2 + g3 = g4 + g5 ∨ g0 + g1 + g2 + g3 + g4 = g5 ∨ g2 = g3 + g4 + g5 + g6 ∨ g4 = g5 ∨ g0 + g1 + g2 + g3 = g5 ∨ g1 = g3 + g4 + g5 + g6
  c32 : g1 = g2 ∨ g1 = g2 + g3 + g4 + g5 ∨ g1 + g2 = g3 + g4 + g5 ∨ g0 + g1 + g2 + g3 = g4 ∨ g0 + g1 + g2 + g3 = g4 + g5 + g6 ∨ g0 + g1 + g2 + g3 + g4 = g5 + g6 ∨ g2 = g3 + g4 + g5 ∨ g4 = g5 + g6 ∨ g0 + g1 + g2 + g3 = g5 + g6 ∨ g1 = g3 + g4 + g5
  c33 : g1 = g2 ∨ g1 = g2 + g3 + g4 ∨ g1 + g2 = g3 + g4 ∨ g0 + g1 + g2 + g3 = g4 + g5 ∨ g0 + g1 + g2 + g3 = g4 + g5 + g6 ∨ g0 + g1 + g2 + g3 + g4 + g5 = g6 ∨ g2 = g3 + g4 ∨ g4 + g5 = g6 ∨ g0 + g1 + g2 + g3 = g6 ∨ g1 = g3 + g4
  c34 : g1 = g2 ∨ g1 = g2 + g3 ∨ g1 + g2 = g3 ∨ g0 + g1 + g2 + g3 + g4 = g5 ∨ g0 + g1 + g2 + g3 + g4 = g5 + g6 ∨ g0 + g1 + g2 + g3 + g4 + g5 = g6 ∨ g2 = g3 ∨ g5 = g6 ∨ g0 + g1 + g2 + g3 + g4 = g6 ∨ g1 = g3
inductive Exceptional (g0 g1 g2 g3 g4 g5 g6 : Int) : Prop where
  | p0 : 1*g1 = 1*g0 → 1*g2 = 1*g0 → 1*g3 = 1*g0 → 1*g4 = 1*g0 → 1*g5 = 1*g0 → 1*g6 = 1*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p1 : 1*g1 = 1*g0 → 1*g2 = 1*g0 → 1*g3 = 1*g0 → 1*g4 = 1*g0 → 1*g5 = 2*g0 → 1*g6 = 1*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p2 : 1*g1 = 2*g0 → 1*g2 = 1*g0 → 1*g3 = 1*g0 → 1*g4 = 1*g0 → 1*g5 = 1*g0 → 1*g6 = 1*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p3 : 1*g1 = 2*g0 → 1*g2 = 1*g0 → 1*g3 = 1*g0 → 1*g4 = 1*g0 → 1*g5 = 1*g0 → 1*g6 = 2*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p4 : 1*g1 = 2*g0 → 1*g2 = 2*g0 → 1*g3 = 1*g0 → 1*g4 = 1*g0 → 1*g5 = 1*g0 → 1*g6 = 3*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p5 : 2*g1 = 1*g0 → 2*g2 = 1*g0 → 2*g3 = 1*g0 → 2*g4 = 1*g0 → 2*g5 = 2*g0 → 2*g6 = 1*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p6 : 2*g1 = 2*g0 → 2*g2 = 1*g0 → 2*g3 = 1*g0 → 2*g4 = 1*g0 → 2*g5 = 1*g0 → 2*g6 = 4*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p7 : 2*g1 = 2*g0 → 2*g2 = 1*g0 → 2*g3 = 1*g0 → 2*g4 = 2*g0 → 2*g5 = 2*g0 → 2*g6 = 2*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p8 : 2*g1 = 2*g0 → 2*g2 = 1*g0 → 2*g3 = 1*g0 → 2*g4 = 2*g0 → 2*g5 = 4*g0 → 2*g6 = 2*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p9 : 2*g1 = 2*g0 → 2*g2 = 2*g0 → 2*g3 = 1*g0 → 2*g4 = 1*g0 → 2*g5 = 2*g0 → 2*g6 = 2*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p10 : 2*g1 = 4*g0 → 2*g2 = 2*g0 → 2*g3 = 1*g0 → 2*g4 = 1*g0 → 2*g5 = 2*g0 → 2*g6 = 2*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p11 : 3*g1 = 1*g0 → 3*g2 = 1*g0 → 3*g3 = 1*g0 → 3*g4 = 2*g0 → 3*g5 = 2*g0 → 3*g6 = 1*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
  | p12 : 4*g1 = 1*g0 → 4*g2 = 1*g0 → 4*g3 = 1*g0 → 4*g4 = 1*g0 → 4*g5 = 2*g0 → 4*g6 = 2*g0 → Exceptional g0 g1 g2 g3 g4 g5 g6
end EightCert
