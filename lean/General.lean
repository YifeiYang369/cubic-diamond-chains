import Completion
namespace AxiomGeneral
open Axiom001
set_option maxHeartbeats 0

theorem general_tail_bound (t : Tail) (psi : Nat) (hb : Bits t) (hr : Regular t) (hi : Interface t psi) : psi + Tau t ≤ 10 := by
 unfold Bits at hb
 unfold Regular at hr
 unfold Interface at hi
 unfold Tau
 omega

open AxiomGraph AxiomGraph.Vertex AxiomBridge AxiomComplete

def maximumWitness : Vertex → Bool
 | a j => j == 0
 | u j _ => j == 0 || j == 2
 | p j => j == 0 || j == 2
 | v j => j == 0 || j == 2
 | z j => j == 0 || j == 2
 | b j => j == 0
 | _ => false

theorem maximum_witness_regular (k : Nat) (hk : 1 ≤ k) : GraphRegular k maximumWitness := by
 intro item hv hs
 cases item with
 | a j =>
   have hj : j=0 := by simpa [maximumWitness] using hs
   subst j; rfl
 | u j i =>
   have hj : j=0 ∨ j=2 := by simpa [maximumWitness] using hs
   rcases hj with hj | hj <;> subst j
   all_goals
     by_cases h0 : i=0
     · subst i; simp [graphDegree,neighbors,maximumWitness]
     · by_cases he : i=k
       · subst i; simp [graphDegree,neighbors,maximumWitness,h0]
       · simp [graphDegree,neighbors,maximumWitness,h0,he]
 | m i => simp [maximumWitness] at hs
 | p j =>
   have hj : j=0 ∨ j=2 := by simpa [maximumWitness] using hs
   rcases hj with hj | hj <;> subst j <;> rfl
 | v j =>
   have hj : j=0 ∨ j=2 := by simpa [maximumWitness] using hs
   rcases hj with hj | hj <;> subst j <;> rfl
 | z j =>
   have hj : j=0 ∨ j=2 := by simpa [maximumWitness] using hs
   rcases hj with hj | hj <;> subst j <;> rfl
 | b j =>
   have hj : j=0 := by simpa [maximumWitness] using hs
   subst j; rfl

theorem maximum_witness_layers (k n : Nat) :
 partialSum (layerWeight k maximumWitness) n=2*n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   simp only [partialSum, layerWeight, bit, maximumWitness] at *
   simp at *
   omega

theorem maximum_witness_count (k : Nat) : count maximumWitness (allVertices k)=2*k+10 := by
 rw [count_all,maximum_witness_layers]
 simp [capWeight, Tau, tail, bit, maximumWitness]
 omega

theorem all_selection_upper (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) : count choice (allVertices k) ≤ 2*k+10 := by
 rw [count_all]
 obtain ⟨psi,hint,hprefix⟩ := concrete_prefix_bound k choice hk hreg
 have ht := general_tail_bound (tail k choice) psi (tail_bits k choice) (tail_regular k choice hreg) hint
 omega

theorem exact_maximum_and_bad_gap (k : Nat) (hk : 1 ≤ k) :
 (∀ choice, GraphRegular k choice → count choice (allVertices k) ≤ 2*k+10) ∧
 (∃ choice, GraphRegular k choice ∧ count choice (allVertices k)=2*k+10) ∧
 (∀ choice item, GraphRegular k choice → IsBad k choice item → count choice (allVertices k) ≤ 2*k+9) ∧
 (∃ choice item, GraphRegular k choice ∧ IsBad k choice item ∧ count choice (allVertices k)=2*k+9) := by
 refine ⟨?_,?_,?_,?_⟩
 · intro choice hreg; exact all_selection_upper k choice hk hreg
 · exact ⟨maximumWitness,maximum_witness_regular k hk,maximum_witness_count k⟩
 · intro choice item hreg bad; exact selection_upper k choice hk hreg item bad
 · exact ⟨selected,v 0,witness_regular k hk,witness_bad k,witness_count k⟩

theorem maximum_has_no_bad (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) (hmax : count choice (allVertices k)=2*k+10) :
 ∀ item, ¬ IsBad k choice item := by
 apply no_bad_if_large k choice hk hreg
 omega

#print axioms exact_maximum_and_bad_gap
#print axioms maximum_has_no_bad
#print axioms general_tail_bound
end AxiomGeneral
