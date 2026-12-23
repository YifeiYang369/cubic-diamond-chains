import Lean
set_option maxHeartbeats 0
namespace Axiom001Layer

structure Layer where
 x1 : Nat
 x2 : Nat
 x3 : Nat
 y1 : Nat
 y2 : Nat
 y3 : Nat
 z1 : Nat
 z2 : Nat
 z3 : Nat
 m : Nat

def Bits (t : Layer) : Prop :=
 t.x1 ≤ 1 ∧ t.x2 ≤ 1 ∧ t.x3 ≤ 1 ∧ t.y1 ≤ 1 ∧ t.y2 ≤ 1 ∧ t.y3 ≤ 1 ∧
 t.z1 ≤ 1 ∧ t.z2 ≤ 1 ∧ t.z3 ≤ 1 ∧ t.m ≤ 1

-- x are preceding strand bits, y current bits, z successor bits.
def Incoming (t : Layer) (psi : Nat) : Prop :=
 (psi = 2 ∧ t.x1=0 ∧ t.x2=0 ∧ t.x3=0) ∨
 (psi = 3 ∧ t.x1+t.x2+t.x3=2 ∧ (t.x1=1 → t.y1=1) ∧ (t.x2=1 → t.y2=1) ∧ (t.x3=1 → t.y3=1)) ∨
 (psi = 4 ∧ t.x1+t.x2+t.x3=2 ∧ (t.x1=1 → t.y1=0) ∧ (t.x2=1 → t.y2=0) ∧ (t.x3=1 → t.y3=0))

def Regular (t : Layer) : Prop :=
 (t.y1=1 → t.x1+t.m+t.z1=2) ∧
 (t.y2=1 → t.x2+t.m+t.z2=2) ∧
 (t.y3=1 → t.x3+t.m+t.z3=2) ∧
 (t.m=1 → t.y1+t.y2+t.y3=2)

def Outgoing (t : Layer) (psi : Nat) : Prop :=
 (psi = 2 ∧ t.y1=0 ∧ t.y2=0 ∧ t.y3=0) ∨
 (psi = 3 ∧ t.y1+t.y2+t.y3=2 ∧ (t.y1=1 → t.z1=1) ∧ (t.y2=1 → t.z2=1) ∧ (t.y3=1 → t.z3=1)) ∨
 (psi = 4 ∧ t.y1+t.y2+t.y3=2 ∧ (t.y1=1 → t.z1=0) ∧ (t.y2=1 → t.z2=0) ∧ (t.y3=1 → t.z3=0))

theorem no_bad_strand_one (t : Layer) (psi : Nat) (hb : Bits t) (hi : Incoming t psi) (hr : Regular t)
 (bad : t.y1=0 ∧ t.x1=1 ∧ t.m=1 ∧ t.z1=1) : False := by
 unfold Bits at hb; unfold Incoming at hi; unfold Regular at hr
 omega

theorem no_bad_strand_2 (t : Layer) (psi : Nat) (hb : Bits t) (hi : Incoming t psi) (hr : Regular t)
 (bad : t.y2=0 ∧ t.x2=1 ∧ t.m=1 ∧ t.z2=1) : False := by
 unfold Bits at hb; unfold Incoming at hi; unfold Regular at hr
 omega

theorem no_bad_strand_3 (t : Layer) (psi : Nat) (hb : Bits t) (hi : Incoming t psi) (hr : Regular t)
 (bad : t.y3=0 ∧ t.x3=1 ∧ t.m=1 ∧ t.z3=1) : False := by
 unfold Bits at hb; unfold Incoming at hi; unfold Regular at hr
 omega

theorem no_bad_centre (t : Layer) (psi : Nat) (hb : Bits t) (hi : Incoming t psi) (hr : Regular t)
 (bad : t.m=0 ∧ t.y1=1 ∧ t.y2=1 ∧ t.y3=1) : False := by
 unfold Bits at hb; unfold Incoming at hi; unfold Regular at hr
 omega

theorem transition (t : Layer) (psi : Nat) (hb : Bits t) (hi : Incoming t psi) (hr : Regular t) :
 ∃ next, Outgoing t next ∧ t.y1+t.y2+t.y3+t.m + psi ≤ 2+next := by
 unfold Bits at hb; unfold Incoming at hi; unfold Regular at hr
 unfold Outgoing
 rcases hi with h | h | h
 · by_cases hm : t.m=0
   · refine ⟨2, Or.inl ⟨rfl, ?_, ?_, ?_⟩, ?_⟩ <;> omega
   · refine ⟨3, Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩), ?_⟩ <;> omega
 · by_cases hm : t.m=0
   · refine ⟨3, Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩), ?_⟩ <;> omega
   · refine ⟨4, Or.inr (Or.inr ⟨rfl, ?_, ?_, ?_, ?_⟩), ?_⟩ <;> omega
 · refine ⟨2, Or.inl ⟨rfl, ?_, ?_, ?_⟩, ?_⟩ <;> omega

structure Cap where
 a1 : Nat
 a2 : Nat
 u1 : Nat
 u2 : Nat
 u3 : Nat
 y1 : Nat
 y2 : Nat
 y3 : Nat
 z1 : Nat
 z2 : Nat
 z3 : Nat
 m : Nat

def CapBits (c : Cap) : Prop :=
 c.a1 ≤ 1 ∧ c.a2 ≤ 1 ∧ c.u1 ≤ 1 ∧ c.u2 ≤ 1 ∧ c.u3 ≤ 1 ∧
 c.y1 ≤ 1 ∧ c.y2 ≤ 1 ∧ c.y3 ≤ 1 ∧ c.z1 ≤ 1 ∧ c.z2 ≤ 1 ∧ c.z3 ≤ 1 ∧ c.m ≤ 1

def CapRegular (c : Cap) : Prop :=
 (c.a1=1 → c.u1+c.u2+c.u3=2) ∧
 (c.a2=1 → c.u1+c.u2+c.u3=2) ∧
 (c.u1=1 → c.a1+c.a2+c.y1=2) ∧
 (c.u2=1 → c.a1+c.a2+c.y2=2) ∧
 (c.u3=1 → c.a1+c.a2+c.y3=2)

def FirstLayerRegular (c : Cap) : Prop :=
 (c.y1=1 → c.u1+c.m+c.z1=2) ∧
 (c.y2=1 → c.u2+c.m+c.z2=2) ∧
 (c.y3=1 → c.u3+c.m+c.z3=2) ∧
 (c.m=1 → c.y1+c.y2+c.y3=2)

def CapState (c : Cap) (psi : Nat) : Prop :=
 (psi=2 ∧ c.u1=0 ∧ c.u2=0 ∧ c.u3=0) ∨
 (psi=3 ∧ c.u1+c.u2+c.u3=2 ∧ (c.u1=1 → c.y1=1) ∧ (c.u2=1 → c.y2=1) ∧ (c.u3=1 → c.y3=1)) ∨
 (psi=4 ∧ c.u1+c.u2+c.u3=2 ∧ (c.u1=1 → c.y1=0) ∧ (c.u2=1 → c.y2=0) ∧ (c.u3=1 → c.y3=0))

theorem initial_state (c : Cap) (hb : CapBits c) (hr : CapRegular c) :
 ∃ psi, CapState c psi ∧ c.a1+c.a2+c.u1+c.u2+c.u3 ≤ psi := by
 unfold CapBits at hb; unfold CapRegular at hr; unfold CapState
 by_cases h0 : c.a1+c.a2=0
 · refine ⟨2, Or.inl ⟨rfl, ?_, ?_, ?_⟩, ?_⟩ <;> omega
 · by_cases h1 : c.a1+c.a2=1
   · refine ⟨3, Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩), ?_⟩ <;> omega
   · refine ⟨4, Or.inr (Or.inr ⟨rfl, ?_, ?_, ?_, ?_⟩), ?_⟩ <;> omega

theorem no_bad_cap_a1 (c : Cap) (hb : CapBits c) (hr : CapRegular c)
 (bad : c.a1=0 ∧ c.u1=1 ∧ c.u2=1 ∧ c.u3=1) : False := by
 unfold CapBits at hb; unfold CapRegular at hr
 omega

theorem no_bad_cap_u1 (c : Cap) (hb : CapBits c) (hr : CapRegular c) (hl : FirstLayerRegular c)
 (bad : c.u1=0 ∧ c.a1=1 ∧ c.a2=1 ∧ c.y1=1) : False := by
 unfold CapBits at hb; unfold CapRegular at hr; unfold FirstLayerRegular at hl
 omega

theorem no_bad_cap_a2 (c : Cap) (hb : CapBits c) (hr : CapRegular c)
 (bad : c.a2=0 ∧ c.u1=1 ∧ c.u2=1 ∧ c.u3=1) : False := by
 unfold CapBits at hb; unfold CapRegular at hr
 omega

theorem no_bad_cap_u2 (c : Cap) (hb : CapBits c) (hr : CapRegular c) (hl : FirstLayerRegular c)
 (bad : c.u2=0 ∧ c.a1=1 ∧ c.a2=1 ∧ c.y2=1) : False := by
 unfold CapBits at hb; unfold CapRegular at hr; unfold FirstLayerRegular at hl
 omega

theorem no_bad_cap_u3 (c : Cap) (hb : CapBits c) (hr : CapRegular c) (hl : FirstLayerRegular c)
 (bad : c.u3=0 ∧ c.a1=1 ∧ c.a2=1 ∧ c.y3=1) : False := by
 unfold CapBits at hb; unfold CapRegular at hr; unfold FirstLayerRegular at hl
 omega

-- The three exclusions cover every possible bad vertex of a claw layer.
def BadLayer (t : Layer) : Prop :=
 (t.y1=0 ∧ t.x1=1 ∧ t.m=1 ∧ t.z1=1) ∨
 (t.y2=0 ∧ t.x2=1 ∧ t.m=1 ∧ t.z2=1) ∨
 (t.y3=0 ∧ t.x3=1 ∧ t.m=1 ∧ t.z3=1) ∨
 (t.m=0 ∧ t.y1=1 ∧ t.y2=1 ∧ t.y3=1)

theorem no_bad_layer (t : Layer) (psi : Nat) (hb : Bits t) (hi : Incoming t psi) (hr : Regular t)
 (bad : BadLayer t) : False := by
 unfold BadLayer at bad
 rcases bad with h1 | h2 | h3 | hm
 · exact no_bad_strand_one t psi hb hi hr h1
 · exact no_bad_strand_2 t psi hb hi hr h2
 · exact no_bad_strand_3 t psi hb hi hr h3
 · exact no_bad_centre t psi hb hi hr hm


def Linked (a b : Layer) : Prop :=
 b.x1=a.y1 ∧ b.x2=a.y2 ∧ b.x3=a.y3 ∧
 b.y1=a.z1 ∧ b.y2=a.z2 ∧ b.y3=a.z3

theorem link_state (a b : Layer) (psi : Nat) (ho : Outgoing a psi) (hl : Linked a b) :
 Incoming b psi := by
 unfold Outgoing at ho; unfold Incoming; unfold Linked at hl
 rcases ho with h | h | h
 · left; omega
 · right; left; omega
 · right; right; omega

-- Induction over an arbitrary linked chain, conditional on local graph encoding.
theorem every_layer_state (layers : Nat → Layer) (n initial : Nat)
 (hb : ∀ i, Bits (layers i)) (hr : ∀ i, Regular (layers i))
 (links : ∀ i, Linked (layers i) (layers (i+1)))
 (hfirst : Incoming (layers 0) initial) :
 ∃ psi, Incoming (layers n) psi := by
 induction n with
 | zero => exact ⟨initial,hfirst⟩
 | succ n ih =>
   obtain ⟨psi, hs⟩ := ih
   obtain ⟨next, ho, _⟩ := transition (layers n) psi (hb n) hs (hr n)
   exact ⟨next, link_state (layers n) (layers (n+1)) next ho (links n)⟩

theorem no_bad_any_layer (layers : Nat → Layer) (n initial : Nat)
 (hb : ∀ i, Bits (layers i)) (hr : ∀ i, Regular (layers i))
 (links : ∀ i, Linked (layers i) (layers (i+1)))
 (hfirst : Incoming (layers 0) initial) : ¬ BadLayer (layers n) := by
 obtain ⟨psi, hs⟩ := every_layer_state layers n initial hb hr links hfirst
 exact no_bad_layer (layers n) psi (hb n) hs (hr n)


-- Finite-chain version: no assumptions about layers beyond n.
theorem finite_layer_state (layers : Nat → Layer) (n initial : Nat)
 (hb : ∀ i, i ≤ n → Bits (layers i))
 (hr : ∀ i, i ≤ n → Regular (layers i))
 (links : ∀ i, i < n → Linked (layers i) (layers (i+1)))
 (hfirst : Incoming (layers 0) initial) :
 ∃ psi, Incoming (layers n) psi := by
 have aux : ∀ j, j ≤ n → ∃ psi, Incoming (layers j) psi := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨initial, hfirst⟩
  | succ j ih =>
    intro hj
    have hjn : j ≤ n := by omega
    have hjlt : j < n := by omega
    obtain ⟨psi, hs⟩ := ih hjn
    obtain ⟨next, ho, _⟩ := transition (layers j) psi (hb j hjn) hs (hr j hjn)
    exact ⟨next, link_state (layers j) (layers (j+1)) next ho (links j hjlt)⟩
 exact aux n (Nat.le_refl n)

theorem no_bad_finite_layer (layers : Nat → Layer) (n initial : Nat)
 (hb : ∀ i, i ≤ n → Bits (layers i))
 (hr : ∀ i, i ≤ n → Regular (layers i))
 (links : ∀ i, i < n → Linked (layers i) (layers (i+1)))
 (hfirst : Incoming (layers 0) initial) : ¬ BadLayer (layers n) := by
 obtain ⟨psi, hs⟩ := finite_layer_state layers n initial hb hr links hfirst
 exact no_bad_layer (layers n) psi (hb n (Nat.le_refl n)) hs (hr n (Nat.le_refl n))

#print axioms no_bad_finite_layer
#print axioms no_bad_any_layer
#print axioms initial_state
#print axioms no_bad_layer
#print axioms transition
end Axiom001Layer
