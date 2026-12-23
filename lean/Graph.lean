import Lean
namespace AxiomGraph
inductive Vertex where
 | a : Nat → Vertex
 | u : Nat → Nat → Vertex
 | m : Nat → Vertex
 | p : Nat → Vertex
 | v : Nat → Vertex
 | z : Nat → Vertex
 | b : Nat → Vertex
 deriving DecidableEq, Repr
open Vertex

def valid (k : Nat) : Vertex → Prop
 | a j => j < 2
 | u j i => j < 3 ∧ i ≤ k
 | m i => 1 ≤ i ∧ i ≤ k
 | p j | v j | z j => j < 3
 | b j => j < 2

def neighbors (k : Nat) : Vertex → List Vertex
 | a _ => [u 0 0,u 1 0,u 2 0]
 | u j i => if i=0 then [a 0,a 1,u j 1]
            else if i=k then [u j (i-1),m i,p j]
            else [u j (i-1),m i,u j (i+1)]
 | m i => [u 0 i,u 1 i,u 2 i]
 | p 0 => [u 0 k,p 1,v 0]
 | p 1 => [u 1 k,p 0,v 0]
 | p 2 => [u 2 k,v 1,v 2]
 | p _ => []
 | v 0 => [p 0,p 1,z 0]
 | v 1 => [p 2,v 2,z 1]
 | v 2 => [p 2,v 1,z 2]
 | v _ => []
 | z j => [v j,b 0,b 1]
 | b _ => [z 0,z 1,z 2]

def selected : Vertex → Bool
 | a j => j == 0
 | u j _ => j < 2
 | p j => j < 2
 | z j => j < 2
 | b _ => true
 | _ => false

def selectedDegree (k : Nat) (v : Vertex) : Nat :=
 ((neighbors k v).filter selected).length

theorem a_degree (k : Nat) : selectedDegree k (a 0) = 2 := by rfl

theorem u_degree (k j i : Nat) (hk : 1 ≤ k) (hj : j < 2) (hi : i ≤ k) :
 selectedDegree k (u j i) = 2 := by
 by_cases h0 : i=0
 · subst i; simp [selectedDegree, neighbors, selected, hj]
 · by_cases hk' : i=k
   · subst i; simp [selectedDegree, neighbors, selected, hj, h0]
   · simp [selectedDegree, neighbors, selected, hj, h0, hk']

theorem p_degree (k j : Nat) (hj : j < 2) : selectedDegree k (p j) = 2 := by
 have h : j=0 ∨ j=1 := by omega
 rcases h with h | h <;> subst j <;> rfl

theorem z_degree (k j : Nat) (hj : j < 2) : selectedDegree k (z j) = 2 := by
 simp [selectedDegree, neighbors, selected]

theorem b_degree (k j : Nat) : selectedDegree k (b j) = 2 := by rfl

theorem selected_vertices_degree (k : Nat) (hk : 1 ≤ k) (vtx : Vertex)
 (hv : valid k vtx) (hs : selected vtx = true) : selectedDegree k vtx=2 := by
 cases vtx with
 | a j =>
   simp [selected] at hs
   subst j
   exact a_degree k
 | u j i =>
   have h : j<2 := by simpa [selected] using hs
   exact u_degree k j i hk h hv.2
 | m i => simp [selected] at hs
 | p j =>
   have h : j<2 := by simpa [selected] using hs
   exact p_degree k j h
 | v j => simp [selected] at hs
 | z j => exact z_degree k j (by simpa [selected] using hs)
 | b j => exact b_degree k j

theorem bad_vertex (k : Nat) : selected (v 0)=false ∧
 ((neighbors k (v 0)).filter selected).length=3 := by constructor <;> rfl
def selectedStrands : Nat → List Vertex
 | 0 => []
 | n+1 => u 0 n :: u 1 n :: selectedStrands n

theorem mem_selectedStrands (j i n : Nat) :
 u j i ∈ selectedStrands n ↔ (j=0 ∨ j=1) ∧ i<n := by
 induction n with
 | zero => simp [selectedStrands]
 | succ n ih =>
   simp only [selectedStrands, List.mem_cons, ih]
   constructor
   · intro h
     rcases h with h | h | h
     · cases h; constructor <;> omega
     · cases h; constructor <;> omega
     · rcases h with ⟨hj, hi⟩; constructor <;> omega
   · intro h
     rcases h with ⟨hj, hi⟩
     by_cases hn : i=n
     · rcases hj with hj | hj <;> subst j <;> subst i <;> simp
     · right; right; constructor <;> omega

theorem selectedStrands_length (n : Nat) : (selectedStrands n).length = 2*n := by
 induction n with
 | zero => rfl
 | succ n ih => simp [selectedStrands, ih]; omega

def selectedVertices (k : Nat) : List Vertex :=
 [a 0] ++ selectedStrands (k+1) ++ [p 0,p 1,z 0,z 1,b 0,b 1]

theorem construction_list_length (k : Nat) : (selectedVertices k).length = 2*k+9 := by
 simp [selectedVertices, selectedStrands_length]
 omega


theorem mem_append (x : Vertex) (xs ys : List Vertex) : x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
 induction xs with
 | nil => simp
 | cons head rest ih => simp [ih, or_assoc]

def Distinct : List Vertex → Prop
 | [] => True
 | head :: rest => head ∉ rest ∧ Distinct rest

theorem distinct_strands_tail (n : Nat) :
 Distinct (selectedStrands n ++ [p 0,p 1,z 0,z 1,b 0,b 1]) := by
 induction n with
 | zero => simp [selectedStrands, Distinct]
 | succ n ih =>
   simp only [selectedStrands, List.cons_append, Distinct]
   refine ⟨?_, ?_, ih⟩
   · simp [mem_append, mem_selectedStrands]
   · simp [mem_append, mem_selectedStrands]


theorem nonstrand_not_mem (item : Vertex) (n : Nat)
 (h : ∀ j i, item ≠ u j i) : item ∉ selectedStrands n := by
 induction n with
 | zero => simp [selectedStrands]
 | succ n ih => simp [selectedStrands, h, ih]

theorem construction_membership (k : Nat) (item : Vertex) :
 item ∈ selectedVertices k ↔ valid k item ∧ selected item = true := by
 cases item with
 | a j =>
   have hn : a j ∉ selectedStrands (k+1) := by
     apply nonstrand_not_mem; intro x y; intro h; cases h
   simp [selectedVertices, mem_append, hn, valid, selected]
   omega
 | u j i =>
   simp [selectedVertices, mem_append, mem_selectedStrands, valid, selected]
   omega
 | m i =>
   have hn : m i ∉ selectedStrands (k+1) := by
     apply nonstrand_not_mem; intro x y; intro h; cases h
   simp [selectedVertices, mem_append, hn, valid, selected]
 | p j =>
   have hn : p j ∉ selectedStrands (k+1) := by
     apply nonstrand_not_mem; intro x y; intro h; cases h
   simp [selectedVertices, mem_append, hn, valid, selected]
   omega
 | v j =>
   have hn : v j ∉ selectedStrands (k+1) := by
     apply nonstrand_not_mem; intro x y; intro h; cases h
   simp [selectedVertices, mem_append, hn, valid, selected]
 | z j =>
   have hn : z j ∉ selectedStrands (k+1) := by
     apply nonstrand_not_mem; intro x y; intro h; cases h
   simp [selectedVertices, mem_append, hn, valid, selected]
   omega
 | b j =>
   have hn : b j ∉ selectedStrands (k+1) := by
     apply nonstrand_not_mem; intro x y; intro h; cases h
   simp [selectedVertices, mem_append, hn, valid, selected]
   omega

theorem construction_distinct (k : Nat) : Distinct (selectedVertices k) := by
 simp only [selectedVertices, List.cons_append, List.nil_append, Distinct]
 constructor
 · simp [mem_append]
   induction k+1 with
   | zero => simp [selectedStrands]
   | succ n ih => simp [selectedStrands, ih]
 · exact distinct_strands_tail (k+1)

theorem construction_certificate (k : Nat) (hk : 1 ≤ k) :
 Distinct (selectedVertices k) ∧
 (selectedVertices k).length = 2*k+9 ∧
 (∀ item, item ∈ selectedVertices k → selectedDegree k item=2) ∧
 v 0 ∉ selectedVertices k ∧
 ((neighbors k (v 0)).filter selected).length=3 := by
 refine ⟨construction_distinct k, construction_list_length k, ?_, ?_, ?_⟩
 · intro item hm
   have h := (construction_membership k item).mp hm
   exact selected_vertices_degree k hk item h.1 h.2
 · intro hm
   have h := (construction_membership k (v 0)).mp hm
   simp [selected] at h
 · rfl

#print axioms construction_certificate
#print axioms construction_membership
#print axioms construction_distinct
#print axioms construction_list_length
#print axioms selected_vertices_degree
#print axioms bad_vertex
end AxiomGraph

