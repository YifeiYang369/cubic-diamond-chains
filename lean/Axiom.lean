import Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Axiom001

structure Tail where
 x1 : Nat
 x2 : Nat
 x3 : Nat
 p1 : Nat
 p2 : Nat
 p3 : Nat
 v1 : Nat
 v2 : Nat
 v3 : Nat
 z1 : Nat
 z2 : Nat
 z3 : Nat
 b1 : Nat
 b2 : Nat
 deriving Repr

def Bits (t : Tail) : Prop :=
 t.x1 ≤ 1 ∧ t.x2 ≤ 1 ∧ t.x3 ≤ 1 ∧ t.p1 ≤ 1 ∧ t.p2 ≤ 1 ∧ t.p3 ≤ 1 ∧
 t.v1 ≤ 1 ∧ t.v2 ≤ 1 ∧ t.v3 ≤ 1 ∧ t.z1 ≤ 1 ∧ t.z2 ≤ 1 ∧ t.z3 ≤ 1 ∧ t.b1 ≤ 1 ∧ t.b2 ≤ 1

def Regular (t : Tail) : Prop :=
 (t.p1 = 1 → t.x1 + t.p2 + t.v1 = 2) ∧
 (t.p2 = 1 → t.x2 + t.p1 + t.v1 = 2) ∧
 (t.p3 = 1 → t.x3 + t.v2 + t.v3 = 2) ∧
 (t.v1 = 1 → t.p1 + t.p2 + t.z1 = 2) ∧
 (t.v2 = 1 → t.p3 + t.v3 + t.z2 = 2) ∧
 (t.v3 = 1 → t.p3 + t.v2 + t.z3 = 2) ∧
 (t.z1 = 1 → t.v1 + t.b1 + t.b2 = 2) ∧
 (t.z2 = 1 → t.v2 + t.b1 + t.b2 = 2) ∧
 (t.z3 = 1 → t.v3 + t.b1 + t.b2 = 2) ∧
 (t.b1 = 1 → t.z1 + t.z2 + t.z3 = 2) ∧
 (t.b2 = 1 → t.z1 + t.z2 + t.z3 = 2)

def Interface (t : Tail) (ψ : Nat) : Prop :=
 (ψ=2 ∧ t.x1=0 ∧ t.x2=0 ∧ t.x3=0) ∨
 (ψ=3 ∧ t.x1+t.x2+t.x3=2 ∧ (t.x1=1 → t.p1=1) ∧ (t.x2=1 → t.p2=1) ∧ (t.x3=1 → t.p3=1)) ∨
 (ψ=4 ∧ t.x1+t.x2+t.x3=2 ∧ (t.x1=1 → t.p1=0) ∧ (t.x2=1 → t.p2=0) ∧ (t.x3=1 → t.p3=0))

def Tau (t : Tail) : Nat := t.p1+t.p2+t.p3+t.v1+t.v2+t.v3+t.z1+t.z2+t.z3+t.b1+t.b2

theorem bad_p3 (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : t.p3=0 ∧ t.x3=1 ∧ t.v2=1 ∧ t.v3=1) : ψ + Tau t ≤ 9 := by
  unfold Bits at hb
  unfold Regular at hr
  unfold Interface at hi
  unfold Tau
  omega

theorem bad_v1 (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : t.v1=0 ∧ t.p1=1 ∧ t.p2=1 ∧ t.z1=1) : ψ + Tau t ≤ 9 := by
  unfold Bits at hb
  unfold Regular at hr
  unfold Interface at hi
  unfold Tau
  omega

theorem bad_z1 (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : t.z1=0 ∧ t.v1=1 ∧ t.b1=1 ∧ t.b2=1) : ψ + Tau t ≤ 9 := by
  unfold Bits at hb
  unfold Regular at hr
  unfold Interface at hi
  unfold Tau
  omega
theorem no_bad_p1 (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : t.p1=0 ∧ t.x1=1 ∧ t.p2=1 ∧ t.v1=1) : False := by
  unfold Bits at hb
  unfold Regular at hr
  unfold Interface at hi
  omega

theorem no_bad_p2 (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : t.p2=0 ∧ t.x2=1 ∧ t.p1=1 ∧ t.v1=1) : False := by
  unfold Bits at hb
  unfold Regular at hr
  unfold Interface at hi
  omega

theorem no_bad_v2 (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : t.v2=0 ∧ t.p3=1 ∧ t.v3=1 ∧ t.z2=1) : False := by
  unfold Bits at hb
  unfold Regular at hr
  unfold Interface at hi
  omega

theorem no_bad_v3 (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : t.v3=0 ∧ t.p3=1 ∧ t.v2=1 ∧ t.z3=1) : False := by
  unfold Bits at hb
  unfold Regular at hr
  unfold Interface at hi
  omega

theorem no_bad_z2 (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : t.z2=0 ∧ t.v2=1 ∧ t.b1=1 ∧ t.b2=1) : False := by
  unfold Bits at hb
  unfold Regular at hr
  unfold Interface at hi
  omega

theorem no_bad_z3 (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : t.z3=0 ∧ t.v3=1 ∧ t.b1=1 ∧ t.b2=1) : False := by
  unfold Bits at hb
  unfold Regular at hr
  unfold Interface at hi
  omega

theorem no_bad_b1 (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : t.b1=0 ∧ t.z1=1 ∧ t.z2=1 ∧ t.z3=1) : False := by
  unfold Bits at hb
  unfold Regular at hr
  unfold Interface at hi
  omega

theorem no_bad_b2 (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : t.b2=0 ∧ t.z1=1 ∧ t.z2=1 ∧ t.z3=1) : False := by
  unfold Bits at hb
  unfold Regular at hr
  unfold Interface at hi
  omega


def BadTail (t : Tail) : Prop :=
 (t.p1=0 ∧ t.x1=1 ∧ t.p2=1 ∧ t.v1=1) ∨
 (t.p2=0 ∧ t.x2=1 ∧ t.p1=1 ∧ t.v1=1) ∨
 (t.p3=0 ∧ t.x3=1 ∧ t.v2=1 ∧ t.v3=1) ∨
 (t.v1=0 ∧ t.p1=1 ∧ t.p2=1 ∧ t.z1=1) ∨
 (t.v2=0 ∧ t.p3=1 ∧ t.v3=1 ∧ t.z2=1) ∨
 (t.v3=0 ∧ t.p3=1 ∧ t.v2=1 ∧ t.z3=1) ∨
 (t.z1=0 ∧ t.v1=1 ∧ t.b1=1 ∧ t.b2=1) ∨
 (t.z2=0 ∧ t.v2=1 ∧ t.b1=1 ∧ t.b2=1) ∨
 (t.z3=0 ∧ t.v3=1 ∧ t.b1=1 ∧ t.b2=1) ∨
 (t.b1=0 ∧ t.z1=1 ∧ t.z2=1 ∧ t.z3=1) ∨
 (t.b2=0 ∧ t.z1=1 ∧ t.z2=1 ∧ t.z3=1)

theorem bad_tail_bound (t : Tail) (ψ : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : BadTail t) : ψ + Tau t ≤ 9 := by
  unfold BadTail at bad
  rcases bad with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · exact False.elim (no_bad_p1 t ψ hb hr hi h0)
  · exact False.elim (no_bad_p2 t ψ hb hr hi h1)
  · exact bad_p3 t ψ hb hr hi h2
  · exact bad_v1 t ψ hb hr hi h3
  · exact False.elim (no_bad_v2 t ψ hb hr hi h4)
  · exact False.elim (no_bad_v3 t ψ hb hr hi h5)
  · exact bad_z1 t ψ hb hr hi h6
  · exact False.elim (no_bad_z2 t ψ hb hr hi h7)
  · exact False.elim (no_bad_z3 t ψ hb hr hi h8)
  · exact False.elim (no_bad_b1 t ψ hb hr hi h9)
  · exact False.elim (no_bad_b2 t ψ hb hr hi h10)

-- The telescoping step is general: local bounds imply the prefix bound.
def partialSum (w : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => partialSum w n + w n

theorem telescoping (w ψ : Nat → Nat) (n : Nat)
 (h : ∀ i, w i + ψ i ≤ 2 + ψ (i+1)) :
 partialSum w n + ψ 0 ≤ 2*n + ψ n := by
 induction n with
 | zero => simp [partialSum]
 | succ n ih =>
   have step := h n
   simp only [partialSum]
   omega

theorem combine_prefix_tail (k pre ψ τ : Nat)
 (hprefix : pre ≤ 2*k + ψ) (htail : ψ+τ ≤ 9) :
 pre+τ ≤ 2*k+9 := by omega

theorem conditional_family_bound (t : Tail) (k pre ψ : Nat)
 (hb : Bits t) (hr : Regular t) (hi : Interface t ψ)
 (bad : BadTail t) (hprefix : pre ≤ 2*k + ψ) :
 pre + Tau t ≤ 2*k + 9 := by
 have ht := bad_tail_bound t ψ hb hr hi bad
 omega

#print axioms conditional_family_bound
#print axioms bad_p3
#print axioms bad_v1
#print axioms bad_z1
#print axioms telescoping
end Axiom001

