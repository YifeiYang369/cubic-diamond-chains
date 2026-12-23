import Graph
namespace GraphProperties
open AxiomGraph AxiomGraph.Vertex
set_option maxHeartbeats 0

theorem degree_three (k : Nat) (x : Vertex) (hx : valid k x) : (neighbors k x).length=3 := by
 cases x with
 | a j => rfl
 | u j i =>
   simp only [neighbors]
   split
   · rfl
   · split <;> rfl
 | m i => rfl
 | p j =>
   have hs : j=0 ∨ j=1 ∨ j=2 := by simp [valid] at hx; omega
   rcases hs with h | h | h <;> subst j <;> rfl
 | v j =>
   have hs : j=0 ∨ j=1 ∨ j=2 := by simp [valid] at hx; omega
   rcases hs with h | h | h <;> subst j <;> rfl
 | z j => rfl
 | b j => rfl

theorem no_loop (k : Nat) (x : Vertex) (hx : valid k x) : x ∉ neighbors k x := by
 cases x with
 | a j => simp [neighbors]
 | u j i =>
   by_cases hi : i=0
   · simp [neighbors,hi]
   · by_cases hk : i=k
     · subst i; simp [neighbors,hi]; omega
     · simp [neighbors,hi,hk]; omega
 | m i => simp [neighbors]
 | p j =>
   have hs : j=0 ∨ j=1 ∨ j=2 := by simp [valid] at hx; omega
   rcases hs with h | h | h <;> subst j <;> simp [neighbors]
 | v j =>
   have hs : j=0 ∨ j=1 ∨ j=2 := by simp [valid] at hx; omega
   rcases hs with h | h | h <;> subst j <;> simp [neighbors]
 | z j => simp [neighbors]
 | b j => simp [neighbors]


theorem neighbors_distinct (k : Nat) (x : Vertex) (hx : valid k x) : Distinct (neighbors k x) := by
 cases x with
 | a j => simp [neighbors,Distinct]
 | u j i =>
   by_cases hi : i=0
   · simp [neighbors,hi,Distinct]
   · by_cases he : i=k
     · subst i; simp [neighbors,hi,Distinct]
     · simp [neighbors,hi,he,Distinct]; omega
 | m i => simp [neighbors,Distinct]
 | p j =>
   have hs : j=0 ∨ j=1 ∨ j=2 := by simp [valid] at hx; omega
   rcases hs with h | h | h <;> subst j <;> simp [neighbors,Distinct]
 | v j =>
   have hs : j=0 ∨ j=1 ∨ j=2 := by simp [valid] at hx; omega
   rcases hs with h | h | h <;> subst j <;> simp [neighbors,Distinct]
 | z j => simp [neighbors,Distinct]
 | b j => simp [neighbors,Distinct]


theorem neighbors_valid (k : Nat) (hk : 1 ≤ k) (x y : Vertex)
 (hx : valid k x) (h : y ∈ neighbors k x) : valid k y := by
 cases x with
 | a j =>
   simp [neighbors] at h
   rcases h with h | h | h <;> subst y <;> simp_all [valid] <;> omega
 | u j i =>
   have bounds : j<3 ∧ i≤k := hx
   by_cases hi : i=0
   · simp [neighbors,hi] at h
     rcases h with h | h | h <;> subst y <;> simp_all [valid] <;> omega
   · by_cases he : i=k
     · subst i
       simp [neighbors,hi] at h
       rcases h with h | h | h <;> subst y <;> simp_all [valid] <;> omega
     · simp [neighbors,hi,he] at h
       rcases h with h | h | h <;> subst y <;> simp_all [valid] <;> omega
 | m i =>
   simp [neighbors] at h
   rcases h with h | h | h <;> subst y <;> simp_all [valid] <;> omega
 | p j =>
   have hs : j=0 ∨ j=1 ∨ j=2 := by simp [valid] at hx; omega
   rcases hs with h0 | h1 | h2 <;> subst j <;> simp [neighbors] at h <;>
     rcases h with h | h | h <;> subst y <;> simp_all [valid] <;> omega
 | v j =>
   have hs : j=0 ∨ j=1 ∨ j=2 := by simp [valid] at hx; omega
   rcases hs with h0 | h1 | h2 <;> subst j <;> simp [neighbors] at h <;>
     rcases h with h | h | h <;> subst y <;> simp_all [valid] <;> omega
 | z j =>
   simp [neighbors] at h
   rcases h with h | h | h <;> subst y <;> simp_all [valid] <;> omega
 | b j =>
   simp [neighbors] at h
   rcases h with h | h | h <;> subst y <;> simp_all [valid] <;> omega

theorem previous_member (k j i : Nat) (hi : 1 ≤ i) (hik : i ≤ k) :
 u j i ∈ neighbors k (u j (i-1)) := by
 by_cases h0 : i-1=0
 · have eq : i=1 := by omega
   subst i
   simp [neighbors]
 · have hne : i-1 ≠ k := by omega
   have heq : i-1+1=i := by omega
   simp [neighbors,h0,hne,heq]

theorem centre_member (k j i : Nat) (hi : 1 ≤ i) :
 m i ∈ neighbors k (u j i) := by
 have h0 : i ≠ 0 := by omega
 by_cases he : i=k
 · subst i; simp [neighbors,h0]
 · simp [neighbors,h0,he]

theorem symmetric (k : Nat) (hk : 1 ≤ k) (x y : Vertex)
 (hx : valid k x) (h : y ∈ neighbors k x) : x ∈ neighbors k y := by
 cases x with
 | a j =>
   simp [neighbors] at h
   rcases h with h | h | h <;> subst y <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> simp_all [valid,neighbors] <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> omega
 | u j i =>
   have bounds : j<3 ∧ i≤k := hx
   by_cases hi : i=0
   · simp [neighbors,hi] at h
     rcases h with h | h | h <;> subst y <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> simp_all [valid,neighbors] <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> omega
   · by_cases he : i=k
     · subst i
       simp [neighbors,hi] at h
       rcases h with h | h | h <;> subst y <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> simp_all [valid,neighbors] <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> omega
     · simp [neighbors,hi,he] at h
       rcases h with h | h | h <;> subst y <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> simp_all [valid,neighbors] <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> omega
 | m i =>
   have hpos : 1 ≤ i := hx.1
   simp [neighbors] at h
   rcases h with h | h | h <;> subst y <;> exact centre_member k _ i hpos
 | p j =>
   have hs : j=0 ∨ j=1 ∨ j=2 := by simp [valid] at hx; omega
   rcases hs with h0 | h1 | h2 <;> subst j <;> simp [neighbors] at h <;>
     rcases h with h | h | h <;> subst y <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> simp_all [valid,neighbors] <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> omega
 | v j =>
   have hs : j=0 ∨ j=1 ∨ j=2 := by simp [valid] at hx; omega
   rcases hs with h0 | h1 | h2 <;> subst j <;> simp [neighbors] at h <;>
     rcases h with h | h | h <;> subst y <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> simp_all [valid,neighbors] <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> omega
 | z j =>
   simp [neighbors] at h
   rcases h with h | h | h <;> subst y <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> simp_all [valid,neighbors] <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> omega
 | b j =>
   simp [neighbors] at h
   rcases h with h | h | h <;> subst y <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> simp_all [valid,neighbors] <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (split <;> simp_all [valid,neighbors])) <;> (try (apply previous_member <;> omega)) <;> (try (apply centre_member <;> omega)) <;> omega


#print axioms symmetric
#print axioms neighbors_valid
#print axioms neighbors_distinct
#print axioms degree_three
#print axioms no_loop
end GraphProperties




