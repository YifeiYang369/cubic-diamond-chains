import Bridge
namespace AxiomComplete
open AxiomGraph AxiomGraph.Vertex AxiomBridge Axiom001Layer

def layerVertices : Nat → List Vertex
 | 0 => []
 | n+1 => [u 0 (n+1),u 1 (n+1),u 2 (n+1),m (n+1)] ++ layerVertices n

def allVertices (k : Nat) : List Vertex :=
 layerVertices k ++ [a 0,a 1,u 0 0,u 1 0,u 2 0,p 0,p 1,p 2,v 0,v 1,v 2,z 0,z 1,z 2,b 0,b 1]

def count (choice : Vertex → Bool) (xs : List Vertex) : Nat := (xs.filter choice).length


def validLayer (n : Nat) : Vertex → Prop
 | u j i => j < 3 ∧ 1 ≤ i ∧ i ≤ n
 | m i => 1 ≤ i ∧ i ≤ n
 | _ => False

theorem layer_membership (n : Nat) (item : Vertex) :
 item ∈ layerVertices n ↔ validLayer n item := by
 induction n with
 | zero => cases item <;> simp [layerVertices, validLayer] <;> omega
 | succ n ih =>
   cases item <;> simp [layerVertices, AxiomGraph.mem_append, ih, validLayer] <;> omega

theorem all_membership (k : Nat) (item : Vertex) :
 item ∈ allVertices k ↔ valid k item := by
 cases item <;> simp [allVertices, AxiomGraph.mem_append, layer_membership, validLayer, valid] <;> omega


theorem layer_vertices_length (n : Nat) : (layerVertices n).length=4*n := by
 induction n with
 | zero => rfl
 | succ n ih => simp [layerVertices,ih]; omega

theorem all_vertices_length (k : Nat) : (allVertices k).length=4*k+16 := by
 simp [allVertices,layer_vertices_length]

theorem all_distinct (k : Nat) : Distinct (allVertices k) := by
 unfold allVertices
 induction k with
 | zero => simp [layerVertices, Distinct]
 | succ n ih =>
   simp only [layerVertices, List.cons_append, List.nil_append, Distinct]
   refine ⟨?_,?_,?_,?_,ih⟩
   all_goals simp [AxiomGraph.mem_append, layer_membership, validLayer] <;> omega

theorem count_append (choice : Vertex → Bool) (xs ys : List Vertex) :
 count choice (xs++ys)=count choice xs+count choice ys := by
 induction xs with
 | nil => simp [count]
 | cons x xs ih =>
   unfold count at *
   cases hx : choice x <;> simp [hx] at * <;> omega

theorem count_cons (choice : Vertex → Bool) (x : Vertex) (xs : List Vertex) :
 count choice (x::xs)=bit choice x + count choice xs := by
 cases h : choice x <;> simp [count, bit, h] <;> omega

theorem count_nil (choice : Vertex → Bool) : count choice [] = 0 := rfl

theorem count_block (choice : Vertex → Bool) (x y z w : Vertex) :
 count choice [x,y,z,w] = bit choice x + bit choice y + bit choice z + bit choice w := by
 unfold count bit
 cases hx : choice x <;> cases hy : choice y <;> cases hz : choice z <;> cases hw : choice w <;> simp [hx,hy,hz,hw]

theorem count_layers (k : Nat) (choice : Vertex → Bool) :
 count choice (layerVertices k) = Axiom001.partialSum (layerWeight k choice) k := by
 induction k with
 | zero => rfl
 | succ k ih =>
   simp only [layerVertices, count_append, count_block, Axiom001.partialSum] 
   unfold layerWeight at *
   rw [ih]
   omega

theorem count_all (k : Nat) (choice : Vertex → Bool) :
 count choice (allVertices k) = capWeight choice + Axiom001.partialSum (layerWeight k choice) k + Axiom001.Tau (tail k choice) := by
 simp only [allVertices, count_append, count_layers, count_cons, count_nil, capWeight, Axiom001.Tau, tail]
 omega


def IsBad (k : Nat) (choice : Vertex → Bool) (item : Vertex) : Prop :=
 valid k item ∧ choice item=false ∧ graphDegree k choice item=3

theorem bad_tail_p0 (k : Nat) (choice : Vertex → Bool)
 (h : IsBad k choice (p 0)) : Axiom001.BadTail (tail k choice) := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (p 0)=0 := by simp [bit,hnot]
 have hsum : bit choice (u 0 k) + bit choice (p 1) + bit choice (v 0) = 3 := by
   simpa only [graphDegree, neighbors, degree_three] using hd
 have h1 := bit_bound choice (u 0 k)
 have h2 := bit_bound choice (p 1)
 have h3 := bit_bound choice (v 0)
 have he1 : bit choice (u 0 k)=1 := by omega
 have he2 : bit choice (p 1)=1 := by omega
 have he3 : bit choice (v 0)=1 := by omega
 simp [Axiom001.BadTail, tail, hzero, he1, he2, he3]

theorem bad_tail_p1 (k : Nat) (choice : Vertex → Bool)
 (h : IsBad k choice (p 1)) : Axiom001.BadTail (tail k choice) := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (p 1)=0 := by simp [bit,hnot]
 have hsum : bit choice (u 1 k) + bit choice (p 0) + bit choice (v 0) = 3 := by
   simpa only [graphDegree, neighbors, degree_three] using hd
 have h1 := bit_bound choice (u 1 k)
 have h2 := bit_bound choice (p 0)
 have h3 := bit_bound choice (v 0)
 have he1 : bit choice (u 1 k)=1 := by omega
 have he2 : bit choice (p 0)=1 := by omega
 have he3 : bit choice (v 0)=1 := by omega
 simp [Axiom001.BadTail, tail, hzero, he1, he2, he3]

theorem bad_tail_p2 (k : Nat) (choice : Vertex → Bool)
 (h : IsBad k choice (p 2)) : Axiom001.BadTail (tail k choice) := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (p 2)=0 := by simp [bit,hnot]
 have hsum : bit choice (u 2 k) + bit choice (v 1) + bit choice (v 2) = 3 := by
   simpa only [graphDegree, neighbors, degree_three] using hd
 have h1 := bit_bound choice (u 2 k)
 have h2 := bit_bound choice (v 1)
 have h3 := bit_bound choice (v 2)
 have he1 : bit choice (u 2 k)=1 := by omega
 have he2 : bit choice (v 1)=1 := by omega
 have he3 : bit choice (v 2)=1 := by omega
 simp [Axiom001.BadTail, tail, hzero, he1, he2, he3]

theorem bad_tail_v0 (k : Nat) (choice : Vertex → Bool)
 (h : IsBad k choice (v 0)) : Axiom001.BadTail (tail k choice) := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (v 0)=0 := by simp [bit,hnot]
 have hsum : bit choice (p 0) + bit choice (p 1) + bit choice (z 0) = 3 := by
   simpa only [graphDegree, neighbors, degree_three] using hd
 have h1 := bit_bound choice (p 0)
 have h2 := bit_bound choice (p 1)
 have h3 := bit_bound choice (z 0)
 have he1 : bit choice (p 0)=1 := by omega
 have he2 : bit choice (p 1)=1 := by omega
 have he3 : bit choice (z 0)=1 := by omega
 simp [Axiom001.BadTail, tail, hzero, he1, he2, he3]

theorem bad_tail_v1 (k : Nat) (choice : Vertex → Bool)
 (h : IsBad k choice (v 1)) : Axiom001.BadTail (tail k choice) := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (v 1)=0 := by simp [bit,hnot]
 have hsum : bit choice (p 2) + bit choice (v 2) + bit choice (z 1) = 3 := by
   simpa only [graphDegree, neighbors, degree_three] using hd
 have h1 := bit_bound choice (p 2)
 have h2 := bit_bound choice (v 2)
 have h3 := bit_bound choice (z 1)
 have he1 : bit choice (p 2)=1 := by omega
 have he2 : bit choice (v 2)=1 := by omega
 have he3 : bit choice (z 1)=1 := by omega
 simp [Axiom001.BadTail, tail, hzero, he1, he2, he3]

theorem bad_tail_v2 (k : Nat) (choice : Vertex → Bool)
 (h : IsBad k choice (v 2)) : Axiom001.BadTail (tail k choice) := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (v 2)=0 := by simp [bit,hnot]
 have hsum : bit choice (p 2) + bit choice (v 1) + bit choice (z 2) = 3 := by
   simpa only [graphDegree, neighbors, degree_three] using hd
 have h1 := bit_bound choice (p 2)
 have h2 := bit_bound choice (v 1)
 have h3 := bit_bound choice (z 2)
 have he1 : bit choice (p 2)=1 := by omega
 have he2 : bit choice (v 1)=1 := by omega
 have he3 : bit choice (z 2)=1 := by omega
 simp [Axiom001.BadTail, tail, hzero, he1, he2, he3]

theorem bad_tail_z0 (k : Nat) (choice : Vertex → Bool)
 (h : IsBad k choice (z 0)) : Axiom001.BadTail (tail k choice) := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (z 0)=0 := by simp [bit,hnot]
 have hsum : bit choice (v 0) + bit choice (b 0) + bit choice (b 1) = 3 := by
   simpa only [graphDegree, neighbors, degree_three] using hd
 have h1 := bit_bound choice (v 0)
 have h2 := bit_bound choice (b 0)
 have h3 := bit_bound choice (b 1)
 have he1 : bit choice (v 0)=1 := by omega
 have he2 : bit choice (b 0)=1 := by omega
 have he3 : bit choice (b 1)=1 := by omega
 simp [Axiom001.BadTail, tail, hzero, he1, he2, he3]

theorem bad_tail_z1 (k : Nat) (choice : Vertex → Bool)
 (h : IsBad k choice (z 1)) : Axiom001.BadTail (tail k choice) := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (z 1)=0 := by simp [bit,hnot]
 have hsum : bit choice (v 1) + bit choice (b 0) + bit choice (b 1) = 3 := by
   simpa only [graphDegree, neighbors, degree_three] using hd
 have h1 := bit_bound choice (v 1)
 have h2 := bit_bound choice (b 0)
 have h3 := bit_bound choice (b 1)
 have he1 : bit choice (v 1)=1 := by omega
 have he2 : bit choice (b 0)=1 := by omega
 have he3 : bit choice (b 1)=1 := by omega
 simp [Axiom001.BadTail, tail, hzero, he1, he2, he3]

theorem bad_tail_z2 (k : Nat) (choice : Vertex → Bool)
 (h : IsBad k choice (z 2)) : Axiom001.BadTail (tail k choice) := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (z 2)=0 := by simp [bit,hnot]
 have hsum : bit choice (v 2) + bit choice (b 0) + bit choice (b 1) = 3 := by
   simpa only [graphDegree, neighbors, degree_three] using hd
 have h1 := bit_bound choice (v 2)
 have h2 := bit_bound choice (b 0)
 have h3 := bit_bound choice (b 1)
 have he1 : bit choice (v 2)=1 := by omega
 have he2 : bit choice (b 0)=1 := by omega
 have he3 : bit choice (b 1)=1 := by omega
 simp [Axiom001.BadTail, tail, hzero, he1, he2, he3]

theorem bad_tail_b0 (k : Nat) (choice : Vertex → Bool)
 (h : IsBad k choice (b 0)) : Axiom001.BadTail (tail k choice) := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (b 0)=0 := by simp [bit,hnot]
 have hsum : bit choice (z 0) + bit choice (z 1) + bit choice (z 2) = 3 := by
   simpa only [graphDegree, neighbors, degree_three] using hd
 have h1 := bit_bound choice (z 0)
 have h2 := bit_bound choice (z 1)
 have h3 := bit_bound choice (z 2)
 have he1 : bit choice (z 0)=1 := by omega
 have he2 : bit choice (z 1)=1 := by omega
 have he3 : bit choice (z 2)=1 := by omega
 simp [Axiom001.BadTail, tail, hzero, he1, he2, he3]

theorem bad_tail_b1 (k : Nat) (choice : Vertex → Bool)
 (h : IsBad k choice (b 1)) : Axiom001.BadTail (tail k choice) := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (b 1)=0 := by simp [bit,hnot]
 have hsum : bit choice (z 0) + bit choice (z 1) + bit choice (z 2) = 3 := by
   simpa only [graphDegree, neighbors, degree_three] using hd
 have h1 := bit_bound choice (z 0)
 have h2 := bit_bound choice (z 1)
 have h3 := bit_bound choice (z 2)
 have he1 : bit choice (z 0)=1 := by omega
 have he2 : bit choice (z 1)=1 := by omega
 have he3 : bit choice (z 2)=1 := by omega
 simp [Axiom001.BadTail, tail, hzero, he1, he2, he3]


theorem selected_three (choice : Vertex → Bool) (x y z : Vertex)
 (hsum : bit choice x+bit choice y+bit choice z=3) :
 bit choice x=1 ∧ bit choice y=1 ∧ bit choice z=1 := by
 have hx := bit_bound choice x
 have hy := bit_bound choice y
 have hz := bit_bound choice z
 omega

theorem no_bad_a0 (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) (h : IsBad k choice (a 0)) : False := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (a 0)=0 := by simp [bit,hnot]
 have hsum : bit choice (u 0 0)+bit choice (u 1 0)+bit choice (u 2 0)=3 := by
   simpa only [graphDegree,neighbors,degree_three] using hd
 obtain ⟨h1,h2,h3⟩ := selected_three choice _ _ _ hsum
 have hc : BadCap (cap k choice) := by simp [BadCap,cap,hzero,h1,h2,h3]
 exact concrete_cap_exclusions k choice hk hreg hc

theorem no_bad_a1 (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) (h : IsBad k choice (a 1)) : False := by
 rcases h with ⟨_, hnot, hd⟩
 have hzero : bit choice (a 1)=0 := by simp [bit,hnot]
 have hsum : bit choice (u 0 0)+bit choice (u 1 0)+bit choice (u 2 0)=3 := by
   simpa only [graphDegree,neighbors,degree_three] using hd
 obtain ⟨h1,h2,h3⟩ := selected_three choice _ _ _ hsum
 have hc : BadCap (cap k choice) := by simp [BadCap,cap,hzero,h1,h2,h3]
 exact concrete_cap_exclusions k choice hk hreg hc

theorem no_bad_u0 (k i : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) (h : IsBad k choice (u 0 i)) : False := by
 rcases h with ⟨hv, hnot, hd⟩
 have hi : i ≤ k := hv.2
 have hzero : bit choice (u 0 i)=0 := by simp [bit,hnot]
 by_cases h0 : i=0
 · subst i
   have hsum : bit choice (a 0)+bit choice (a 1)+bit choice (u 0 1)=3 := by
     simpa only [graphDegree,neighbors,if_true,degree_three] using hd
   obtain ⟨h1,h2,h3⟩ := selected_three choice _ _ _ hsum
   have hc : BadCap (cap k choice) := by simp [BadCap,cap,hzero,h1,h2,h3]
   exact concrete_cap_exclusions k choice hk hreg hc
 · have hsum : bit choice (u 0 (i-1))+bit choice (m i)+bit choice (next k 0 i)=3 := by
     by_cases heq : i=k
     · simpa only [graphDegree,neighbors,if_neg h0,if_pos heq,next,degree_three] using hd
     · simpa only [graphDegree,neighbors,if_neg h0,if_neg heq,next,degree_three] using hd
   obtain ⟨h1,h2,h3⟩ := selected_three choice _ _ _ hsum
   have hl : BadLayer (layer k choice i) := by simp [BadLayer,layer,hzero,h1,h2,h3]
   exact concrete_no_bad_layer k i choice ⟨by omega,hi⟩ hreg hl

theorem no_bad_u1 (k i : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) (h : IsBad k choice (u 1 i)) : False := by
 rcases h with ⟨hv, hnot, hd⟩
 have hi : i ≤ k := hv.2
 have hzero : bit choice (u 1 i)=0 := by simp [bit,hnot]
 by_cases h0 : i=0
 · subst i
   have hsum : bit choice (a 0)+bit choice (a 1)+bit choice (u 1 1)=3 := by
     simpa only [graphDegree,neighbors,if_true,degree_three] using hd
   obtain ⟨h1,h2,h3⟩ := selected_three choice _ _ _ hsum
   have hc : BadCap (cap k choice) := by simp [BadCap,cap,hzero,h1,h2,h3]
   exact concrete_cap_exclusions k choice hk hreg hc
 · have hsum : bit choice (u 1 (i-1))+bit choice (m i)+bit choice (next k 1 i)=3 := by
     by_cases heq : i=k
     · simpa only [graphDegree,neighbors,if_neg h0,if_pos heq,next,degree_three] using hd
     · simpa only [graphDegree,neighbors,if_neg h0,if_neg heq,next,degree_three] using hd
   obtain ⟨h1,h2,h3⟩ := selected_three choice _ _ _ hsum
   have hl : BadLayer (layer k choice i) := by simp [BadLayer,layer,hzero,h1,h2,h3]
   exact concrete_no_bad_layer k i choice ⟨by omega,hi⟩ hreg hl

theorem no_bad_u2 (k i : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) (h : IsBad k choice (u 2 i)) : False := by
 rcases h with ⟨hv, hnot, hd⟩
 have hi : i ≤ k := hv.2
 have hzero : bit choice (u 2 i)=0 := by simp [bit,hnot]
 by_cases h0 : i=0
 · subst i
   have hsum : bit choice (a 0)+bit choice (a 1)+bit choice (u 2 1)=3 := by
     simpa only [graphDegree,neighbors,if_true,degree_three] using hd
   obtain ⟨h1,h2,h3⟩ := selected_three choice _ _ _ hsum
   have hc : BadCap (cap k choice) := by simp [BadCap,cap,hzero,h1,h2,h3]
   exact concrete_cap_exclusions k choice hk hreg hc
 · have hsum : bit choice (u 2 (i-1))+bit choice (m i)+bit choice (next k 2 i)=3 := by
     by_cases heq : i=k
     · simpa only [graphDegree,neighbors,if_neg h0,if_pos heq,next,degree_three] using hd
     · simpa only [graphDegree,neighbors,if_neg h0,if_neg heq,next,degree_three] using hd
   obtain ⟨h1,h2,h3⟩ := selected_three choice _ _ _ hsum
   have hl : BadLayer (layer k choice i) := by simp [BadLayer,layer,hzero,h1,h2,h3]
   exact concrete_no_bad_layer k i choice ⟨by omega,hi⟩ hreg hl

theorem no_bad_m (k i : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) (h : IsBad k choice (m i)) : False := by
 rcases h with ⟨hv,hnot,hd⟩
 have hzero : bit choice (m i)=0 := by simp [bit,hnot]
 have hsum : bit choice (u 0 i)+bit choice (u 1 i)+bit choice (u 2 i)=3 := by
   simpa only [graphDegree,neighbors,degree_three] using hd
 obtain ⟨h1,h2,h3⟩ := selected_three choice _ _ _ hsum
 have hl : BadLayer (layer k choice i) := by simp [BadLayer,layer,hzero,h1,h2,h3]
 exact concrete_no_bad_layer k i choice hv hreg hl


theorem bad_is_tail (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) (item : Vertex) (bad : IsBad k choice item) :
 Axiom001.BadTail (tail k choice) := by
 cases item with
 | a j =>
   have bound : j<2 := bad.1
   have casesJ : j=0 ∨ j=1 := by omega
   rcases casesJ with h | h <;> subst j
   · exact False.elim (no_bad_a0 k choice hk hreg bad)
   · exact False.elim (no_bad_a1 k choice hk hreg bad)
 | u j i =>
   have bound : j<3 := bad.1.1
   have casesJ : j=0 ∨ j=1 ∨ j=2 := by omega
   rcases casesJ with h | h | h <;> subst j
   · exact False.elim (no_bad_u0 k i choice hk hreg bad)
   · exact False.elim (no_bad_u1 k i choice hk hreg bad)
   · exact False.elim (no_bad_u2 k i choice hk hreg bad)
 | m i => exact False.elim (no_bad_m k i choice hk hreg bad)
 | p j =>
   have bound : j<3 := bad.1
   have casesJ : j=0 ∨ j=1 ∨ j=2 := by omega
   rcases casesJ with h | h | h <;> subst j
   · exact bad_tail_p0 k choice bad
   · exact bad_tail_p1 k choice bad
   · exact bad_tail_p2 k choice bad
 | v j =>
   have bound : j<3 := bad.1
   have casesJ : j=0 ∨ j=1 ∨ j=2 := by omega
   rcases casesJ with h | h | h <;> subst j
   · exact bad_tail_v0 k choice bad
   · exact bad_tail_v1 k choice bad
   · exact bad_tail_v2 k choice bad
 | z j =>
   have bound : j<3 := bad.1
   have casesJ : j=0 ∨ j=1 ∨ j=2 := by omega
   rcases casesJ with h | h | h <;> subst j
   · exact bad_tail_z0 k choice bad
   · exact bad_tail_z1 k choice bad
   · exact bad_tail_z2 k choice bad
 | b j =>
   have bound : j<2 := bad.1
   have casesJ : j=0 ∨ j=1 := by omega
   rcases casesJ with h | h <;> subst j
   · exact bad_tail_b0 k choice bad
   · exact bad_tail_b1 k choice bad

theorem selection_upper (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) (item : Vertex) (bad : IsBad k choice item) :
 count choice (allVertices k) ≤ 2*k+9 := by
 rw [count_all]
 exact concrete_bad_tail_upper k choice hk hreg (bad_is_tail k choice hk hreg item bad)


theorem witness_regular (k : Nat) (hk : 1 ≤ k) : GraphRegular k selected := by
 intro item hv hs
 exact selected_vertices_degree k hk item hv hs

theorem witness_bad (k : Nat) : IsBad k selected (v 0) := by
 constructor
 · simp [valid]
 constructor
 · rfl
 · rfl

theorem witness_layer_sum (k n : Nat) :
 Axiom001.partialSum (layerWeight k selected) n = 2*n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   simp only [Axiom001.partialSum, layerWeight, bit, selected] at *
   simp at *
   omega

theorem witness_count (k : Nat) : count selected (allVertices k)=2*k+9 := by
 rw [count_all, witness_layer_sum]
 simp [capWeight, Axiom001.Tau, tail, bit, selected]
 omega

theorem exact_bad_optimum (k : Nat) (hk : 1 ≤ k) :
 (∀ choice item, GraphRegular k choice → IsBad k choice item → count choice (allVertices k) ≤ 2*k+9) ∧
 (∃ choice item, GraphRegular k choice ∧ IsBad k choice item ∧ count choice (allVertices k)=2*k+9) := by
 constructor
 · intro choice item hr bad
   exact selection_upper k choice hk hr item bad
 · exact ⟨selected, v 0, witness_regular k hk, witness_bad k, witness_count k⟩


theorem no_bad_if_large (k : Nat) (choice : Vertex → Bool) (hk : 1 ≤ k)
 (hreg : GraphRegular k choice) (hlarge : 2*k+10 ≤ count choice (allVertices k)) :
 ∀ item, ¬ IsBad k choice item := by
 intro item bad
 have hupper := selection_upper k choice hk hreg item bad
 omega

#print axioms no_bad_if_large
#print axioms exact_bad_optimum
#print axioms witness_count
#print axioms selection_upper
#print axioms all_vertices_length
#print axioms all_membership
#print axioms all_distinct
end AxiomComplete


