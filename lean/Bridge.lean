import Layer
import Graph
import Axiom
namespace AxiomBridge
open AxiomGraph AxiomGraph.Vertex Axiom001Layer

def bit (choice : Vertex → Bool) (x : Vertex) : Nat := if choice x then 1 else 0

theorem bit_bound (choice : Vertex → Bool) (x : Vertex) : bit choice x ≤ 1 := by
 unfold bit; split <;> omega

theorem degree_three (choice : Vertex → Bool) (a b c : Vertex) :
 ([a,b,c].filter choice).length = bit choice a + bit choice b + bit choice c := by
 simp only [bit]
 cases ha : choice a <;> cases hb : choice b <;> cases hc : choice c <;> simp [ha,hb,hc]

def next (k : Nat) (j i : Nat) : Vertex := if i=k then p j else u j (i+1)

def layer (k : Nat) (choice : Vertex → Bool) (i : Nat) : Layer := {
 x1 := bit choice (u 0 (i-1)), x2 := bit choice (u 1 (i-1)), x3 := bit choice (u 2 (i-1)),
 y1 := bit choice (u 0 i), y2 := bit choice (u 1 i), y3 := bit choice (u 2 i),
 z1 := bit choice (next k 0 i), z2 := bit choice (next k 1 i), z3 := bit choice (next k 2 i),
 m := bit choice (Vertex.m i) }

def graphDegree (k : Nat) (choice : Vertex → Bool) (x : Vertex) : Nat :=
 ((neighbors k x).filter choice).length

def GraphRegular (k : Nat) (choice : Vertex → Bool) : Prop :=
 ∀ x, valid k x → choice x = true → graphDegree k choice x = 2

theorem layer_bits (k i : Nat) (choice : Vertex → Bool) : Bits (layer k choice i) := by
 simp only [Bits, layer]
 exact ⟨bit_bound .., bit_bound .., bit_bound .., bit_bound .., bit_bound ..,
        bit_bound .., bit_bound .., bit_bound .., bit_bound .., bit_bound ..⟩

theorem chosen_of_bit (choice : Vertex → Bool) (x : Vertex) (h : bit choice x=1) : choice x = true := by
 unfold bit at h
 cases hc : choice x <;> simp [hc] at *

theorem layer_regular (k i : Nat) (choice : Vertex → Bool)
 (hi : 1 ≤ i ∧ i ≤ k) (hreg : GraphRegular k choice) : Regular (layer k choice i) := by
 have hz : i ≠ 0 := by omega
 simp only [Regular, layer]
 constructor
 · intro h
   have hsel := chosen_of_bit choice (u 0 i) h
   have hdeg := hreg (u 0 i) (by simp [valid]; omega) hsel
   by_cases heq : i=k
   · simp only [graphDegree, neighbors, if_neg hz, if_pos heq, degree_three] at hdeg
     simpa only [next, if_pos heq] using hdeg
   · simp only [graphDegree, neighbors, if_neg hz, if_neg heq, degree_three] at hdeg
     simpa only [next, if_neg heq] using hdeg
 constructor
 · intro h
   have hsel := chosen_of_bit choice (u 1 i) h
   have hdeg := hreg (u 1 i) (by simp [valid]; omega) hsel
   by_cases heq : i=k
   · simp only [graphDegree, neighbors, if_neg hz, if_pos heq, degree_three] at hdeg
     simpa only [next, if_pos heq] using hdeg
   · simp only [graphDegree, neighbors, if_neg hz, if_neg heq, degree_three] at hdeg
     simpa only [next, if_neg heq] using hdeg
 constructor
 · intro h
   have hsel := chosen_of_bit choice (u 2 i) h
   have hdeg := hreg (u 2 i) (by simp [valid]; omega) hsel
   by_cases heq : i=k
   · simp only [graphDegree, neighbors, if_neg hz, if_pos heq, degree_three] at hdeg
     simpa only [next, if_pos heq] using hdeg
   · simp only [graphDegree, neighbors, if_neg hz, if_neg heq, degree_three] at hdeg
     simpa only [next, if_neg heq] using hdeg
 · intro h
   have hsel := chosen_of_bit choice (Vertex.m i) h
   have hdeg := hreg (Vertex.m i) (by simpa [valid] using hi) hsel
   simpa [graphDegree, neighbors, degree_three] using hdeg

theorem layers_link (k i : Nat) (choice : Vertex → Bool) (hi : i < k) :
 Linked (layer k choice i) (layer k choice (i+1)) := by
 have hne : i ≠ k := by omega
 simp [Linked, layer, next, hne]

def cap (k : Nat) (choice : Vertex → Bool) : Cap := {
 a1 := bit choice (a 0), a2 := bit choice (a 1),
 u1 := bit choice (u 0 0), u2 := bit choice (u 1 0), u3 := bit choice (u 2 0),
 y1 := bit choice (u 0 1), y2 := bit choice (u 1 1), y3 := bit choice (u 2 1),
 z1 := bit choice (next k 0 1), z2 := bit choice (next k 1 1), z3 := bit choice (next k 2 1),
 m := bit choice (Vertex.m 1) }

theorem cap_bits (k : Nat) (choice : Vertex → Bool) : CapBits (cap k choice) := by
 simp only [CapBits, cap]
 exact ⟨bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,
        bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..⟩

theorem cap_regular (k : Nat) (choice : Vertex → Bool) (hreg : GraphRegular k choice) :
 CapRegular (cap k choice) := by
 simp only [CapRegular, cap]
 constructor
 · intro h
   have hd := hreg (a 0) (by simp [valid]) (chosen_of_bit choice (a 0) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (a 1) (by simp [valid]) (chosen_of_bit choice (a 1) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (u 0 0) (by simp [valid]) (chosen_of_bit choice (u 0 0) h)
   simpa only [graphDegree, neighbors, if_true, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (u 1 0) (by simp [valid]) (chosen_of_bit choice (u 1 0) h)
   simpa only [graphDegree, neighbors, if_true, degree_three] using hd
 · intro h
   have hd := hreg (u 2 0) (by simp [valid]) (chosen_of_bit choice (u 2 0) h)
   simpa only [graphDegree, neighbors, if_true, degree_three] using hd

theorem first_state (k : Nat) (choice : Vertex → Bool) (hreg : GraphRegular k choice) :
 ∃ psi, Incoming (layer k choice 1) psi := by
 obtain ⟨psi, hs, _⟩ := initial_state (cap k choice) (cap_bits k choice) (cap_regular k choice hreg)
 refine ⟨psi, ?_⟩
 simpa [CapState, Incoming, cap, layer] using hs

-- Every concrete internal layer is covered, with no infinite-extension premise.
theorem concrete_no_bad_layer (k i : Nat) (choice : Vertex → Bool)
 (hi : 1 ≤ i ∧ i ≤ k) (hreg : GraphRegular k choice) :
 ¬ BadLayer (layer k choice i) := by
 let chain : Nat → Layer := fun j => layer k choice (j+1)
 obtain ⟨initial, hfirst⟩ := first_state k choice hreg
 have hb : ∀ j, j ≤ i-1 → Bits (chain j) := by
   intro j _; exact layer_bits k (j+1) choice
 have hr : ∀ j, j ≤ i-1 → Regular (chain j) := by
   intro j hj
   apply layer_regular
   · constructor <;> omega
   · exact hreg
 have hl : ∀ j, j < i-1 → Linked (chain j) (chain (j+1)) := by
   intro j hj
   dsimp [chain]
   have hlt : j+1 < k := by omega
   have link := layers_link k (j+1) choice hlt
   simpa only [Nat.add_assoc] using link
 have h := no_bad_finite_layer chain (i-1) initial hb hr hl hfirst
 simpa only [chain, Nat.sub_add_cancel hi.1] using h

theorem cap_first_regular (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) : FirstLayerRegular (cap k choice) := by
 have h := layer_regular k 1 choice ⟨Nat.le_refl 1,hk⟩ hreg
 simpa [FirstLayerRegular, Regular, cap, layer] using h

-- Exclude each of the five first-cap vertices for the concrete graph.
def BadCap (c : Cap) : Prop :=
 (c.a1=0 ∧ c.u1=1 ∧ c.u2=1 ∧ c.u3=1) ∨
 (c.a2=0 ∧ c.u1=1 ∧ c.u2=1 ∧ c.u3=1) ∨
 (c.u1=0 ∧ c.a1=1 ∧ c.a2=1 ∧ c.y1=1) ∨
 (c.u2=0 ∧ c.a1=1 ∧ c.a2=1 ∧ c.y2=1) ∨
 (c.u3=0 ∧ c.a1=1 ∧ c.a2=1 ∧ c.y3=1)

theorem concrete_cap_exclusions (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) : ¬ BadCap (cap k choice) := by
 intro bad
 have hb := cap_bits k choice
 have hr := cap_regular k choice hreg
 have hl := cap_first_regular k choice hk hreg
 rcases bad with h | h | h | h | h
 · exact no_bad_cap_a1 (cap k choice) hb hr h
 · exact no_bad_cap_a2 (cap k choice) hb hr h
 · exact no_bad_cap_u1 (cap k choice) hb hr hl h
 · exact no_bad_cap_u2 (cap k choice) hb hr hl h
 · exact no_bad_cap_u3 (cap k choice) hb hr hl h


def tail (k : Nat) (choice : Vertex → Bool) : Axiom001.Tail := {
 x1 := bit choice (u 0 k), x2 := bit choice (u 1 k), x3 := bit choice (u 2 k),
 p1 := bit choice (p 0), p2 := bit choice (p 1), p3 := bit choice (p 2),
 v1 := bit choice (v 0), v2 := bit choice (v 1), v3 := bit choice (v 2),
 z1 := bit choice (z 0), z2 := bit choice (z 1), z3 := bit choice (z 2),
 b1 := bit choice (b 0), b2 := bit choice (b 1) }

theorem tail_bits (k : Nat) (choice : Vertex → Bool) : Axiom001.Bits (tail k choice) := by
 simp only [Axiom001.Bits, tail]
 exact ⟨bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,
        bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..,bit_bound ..⟩

theorem tail_regular (k : Nat) (choice : Vertex → Bool) (hreg : GraphRegular k choice) :
 Axiom001.Regular (tail k choice) := by
 simp only [Axiom001.Regular, tail]
 constructor
 · intro h
   have hd := hreg (p 0) (by simp [valid]) (chosen_of_bit choice (p 0) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (p 1) (by simp [valid]) (chosen_of_bit choice (p 1) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (p 2) (by simp [valid]) (chosen_of_bit choice (p 2) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (v 0) (by simp [valid]) (chosen_of_bit choice (v 0) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (v 1) (by simp [valid]) (chosen_of_bit choice (v 1) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (v 2) (by simp [valid]) (chosen_of_bit choice (v 2) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (z 0) (by simp [valid]) (chosen_of_bit choice (z 0) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (z 1) (by simp [valid]) (chosen_of_bit choice (z 1) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (z 2) (by simp [valid]) (chosen_of_bit choice (z 2) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 constructor
 · intro h
   have hd := hreg (b 0) (by simp [valid]) (chosen_of_bit choice (b 0) h)
   simpa only [graphDegree, neighbors, degree_three] using hd
 · intro h
   have hd := hreg (b 1) (by simp [valid]) (chosen_of_bit choice (b 1) h)
   simpa only [graphDegree, neighbors, degree_three] using hd

theorem tail_interface (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) : ∃ psi, Axiom001.Interface (tail k choice) psi := by
 let chain : Nat → Layer := fun j => layer k choice (j+1)
 obtain ⟨initial, hfirst⟩ := first_state k choice hreg
 have hb : ∀ j, j ≤ k-1 → Bits (chain j) := by
   intro j _; exact layer_bits k (j+1) choice
 have hr : ∀ j, j ≤ k-1 → Regular (chain j) := by
   intro j hj
   apply layer_regular
   · constructor <;> omega
   · exact hreg
 have hl : ∀ j, j < k-1 → Linked (chain j) (chain (j+1)) := by
   intro j hj
   dsimp [chain]
   have hlt : j+1 < k := by omega
   have link := layers_link k (j+1) choice hlt
   simpa only [Nat.add_assoc] using link
 obtain ⟨psi, hin⟩ := finite_layer_state chain (k-1) initial hb hr hl hfirst
 have hlast : Incoming (layer k choice k) psi := by
   simpa only [chain, Nat.sub_add_cancel hk] using hin
 obtain ⟨nextpsi, hout, _⟩ := transition (layer k choice k) psi (layer_bits k k choice) hlast
   (layer_regular k k choice ⟨hk,Nat.le_refl k⟩ hreg)
 refine ⟨nextpsi, ?_⟩
 simpa [Outgoing, Axiom001.Interface, layer, tail, next] using hout


def capWeight (choice : Vertex → Bool) : Nat :=
 bit choice (a 0)+bit choice (a 1)+bit choice (u 0 0)+bit choice (u 1 0)+bit choice (u 2 0)

def layerWeight (k : Nat) (choice : Vertex → Bool) (j : Nat) : Nat :=
 bit choice (u 0 (j+1))+bit choice (u 1 (j+1))+bit choice (u 2 (j+1))+bit choice (Vertex.m (j+1))

theorem concrete_prefix_bound (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) :
 ∃ psi, Axiom001.Interface (tail k choice) psi ∧
  capWeight choice + Axiom001.partialSum (layerWeight k choice) k ≤ 2*k+psi := by
 obtain ⟨initial, hc, hw⟩ := initial_state (cap k choice) (cap_bits k choice) (cap_regular k choice hreg)
 have hfirst : Incoming (layer k choice 1) initial := by
   simpa [CapState, Incoming, cap, layer] using hc
 have hw0 : capWeight choice ≤ initial := by simpa [capWeight, cap] using hw
 have aux : ∀ j, j < k → ∃ psi, Incoming (layer k choice (j+1)) psi ∧
     capWeight choice + Axiom001.partialSum (layerWeight k choice) j ≤ 2*j+psi := by
   intro j
   induction j with
   | zero =>
     intro _
     refine ⟨initial,hfirst,?_⟩
     simpa [Axiom001.partialSum] using hw0
   | succ j ih =>
     intro hj
     have hjk : j < k := by omega
     obtain ⟨psi, hin, hbound⟩ := ih hjk
     have hvalid : 1 ≤ j+1 ∧ j+1 ≤ k := by omega
     obtain ⟨nextpsi,hout,hstep⟩ := transition (layer k choice (j+1)) psi
       (layer_bits k (j+1) choice) hin (layer_regular k (j+1) choice hvalid hreg)
     have hlink := layers_link k (j+1) choice (by omega)
     have hinNext := link_state _ _ nextpsi hout hlink
     refine ⟨nextpsi, ?_, ?_⟩
     · simpa only [Nat.add_assoc] using hinNext
     · simp only [Axiom001.partialSum, layerWeight]
       simp only [layer, layerWeight] at hstep
       omega
 have hlastidx : k-1 < k := by omega
 obtain ⟨psi, hin, hbound⟩ := aux (k-1) hlastidx
 have hinLast : Incoming (layer k choice k) psi := by
   simpa only [Nat.sub_add_cancel hk] using hin
 obtain ⟨nextpsi,hout,hstep⟩ := transition (layer k choice k) psi
   (layer_bits k k choice) hinLast (layer_regular k k choice ⟨hk,Nat.le_refl k⟩ hreg)
 have hinterface : Axiom001.Interface (tail k choice) nextpsi := by
   simpa [Outgoing, Axiom001.Interface, layer, tail, next] using hout
 refine ⟨nextpsi,hinterface,?_⟩
 have hkexpr : k-1+1=k := Nat.sub_add_cancel hk
 have hsum : Axiom001.partialSum (layerWeight k choice) k =
   Axiom001.partialSum (layerWeight k choice) (k-1) + layerWeight k choice (k-1) := by
   have hrec : Axiom001.partialSum (layerWeight k choice) (k-1+1) =
     Axiom001.partialSum (layerWeight k choice) (k-1) + layerWeight k choice (k-1) := rfl
   simpa only [hkexpr] using hrec
 rw [hsum]
 simp only [layer, layerWeight, Nat.sub_add_cancel hk] at hstep ⊢
 omega


-- The objective is the explicit sum of all prefix and tail membership bits.
theorem concrete_bad_tail_upper (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) (bad : Axiom001.BadTail (tail k choice)) :
 capWeight choice + Axiom001.partialSum (layerWeight k choice) k + Axiom001.Tau (tail k choice) ≤ 2*k+9 := by
 obtain ⟨psi, hint, hpre⟩ := concrete_prefix_bound k choice hk hreg
 have htail := Axiom001.bad_tail_bound (tail k choice) psi (tail_bits k choice)
   (tail_regular k choice hreg) hint bad
 omega

#print axioms concrete_bad_tail_upper
#print axioms concrete_prefix_bound
#print axioms tail_interface
#print axioms tail_regular
#print axioms concrete_cap_exclusions
#print axioms concrete_no_bad_layer
#print axioms first_state
#print axioms layer_regular
end AxiomBridge


