import DiamondAudit
open DiamondChainCore
set_option maxHeartbeats 0
namespace DiamondGraphBridge

theorem tile0 (k i : Nat) (hi : i < k) :
 diamondNeighbors k (18+4*i) = [18+4*i+1,18+4*i+2,if i=0 then 0 else 18+4*(i-1)+3] := by
 have ha : ¬ (18+4*i < 18) := by omega
 have hdiv : (18+4*i-18)/4 = i := by omega
 have hmod : (18+4*i-18)%4 = 0 := by omega
 simp only [diamondNeighbors, if_neg ha, hdiv, hmod, if_pos hi]

theorem tile1 (k i : Nat) (hi : i < k) :
 diamondNeighbors k (18+4*i+1) = [18+4*i,18+4*i+2,18+4*i+3] := by
 have ha : ¬ (18+4*i+1 < 18) := by omega
 have hdiv : (18+4*i+1-18)/4 = i := by omega
 have hmod : (18+4*i+1-18)%4 = 1 := by omega
 simp only [diamondNeighbors, if_neg ha, hdiv, hmod, if_pos hi]

theorem tile2 (k i : Nat) (hi : i < k) :
 diamondNeighbors k (18+4*i+2) = [18+4*i,18+4*i+1,18+4*i+3] := by
 have ha : ¬ (18+4*i+2 < 18) := by omega
 have hdiv : (18+4*i+2-18)/4 = i := by omega
 have hmod : (18+4*i+2-18)%4 = 2 := by omega
 simp only [diamondNeighbors, if_neg ha, hdiv, hmod, if_pos hi]

theorem tile3 (k i : Nat) (hi : i < k) :
 diamondNeighbors k (18+4*i+3) = [18+4*i+1,18+4*i+2,if i+1=k then 2 else 18+4*(i+1)] := by
 have ha : ¬ (18+4*i+3 < 18) := by omega
 have hdiv : (18+4*i+3-18)/4 = i := by omega
 have hmod : (18+4*i+3-18)%4 = 3 := by omega
 simp only [diamondNeighbors, if_neg ha, hdiv, hmod, if_pos hi]

def graphDegree (k : Nat) (s : Nat → Bool) (v : Nat) : Nat :=
  ((diamondNeighbors k v).filter s).length

def graphRegular (k : Nat) (s : Nat → Bool) : Prop :=
  ∀ v, v < 18+4*k → s v = true → graphDegree k s v = 2

def coreAgree (m : Nat) (s : Nat → Bool) : Prop :=
  ∀ v, v < 18 → s v = selected m v

theorem core_nbr_bound (v u : Nat) (hv : v < 18) (hu : u ∈ nbr v) : u < 18 := by
  have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨
      v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst v <;> simp [nbr] at hu <;> omega

theorem filters_agree (xs : List Nat) (m : Nat) (s : Nat → Bool)
    (ha : coreAgree m s) (hb : ∀ x ∈ xs, x < 18) :
    xs.filter s = xs.filter (selected m) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < 18 := hb x (by simp)
    have hs : s x = selected m x := ha x hx
    have ht : ∀ y ∈ xs, y < 18 := by
      intro y hy
      exact hb y (by simp [hy])
    simp [List.filter, hs, ih ht]

theorem filter_append' (xs ys : List Nat) (s : Nat → Bool) :
    (xs ++ ys).filter s = xs.filter s ++ ys.filter s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : s x <;> simp [List.filter, hx, ih]

theorem singleton_count (s : Nat → Bool) (x : Nat) :
    ([x].filter s).length = DiamondChainTransfer.bit (s x) := by
  cases hx : s x <;> simp [List.filter, DiamondChainTransfer.bit, hx]

theorem core_degree (k m v : Nat) (s : Nat → Bool) (hv : v < 18)
    (ha : coreAgree m s) :
    graphDegree k s v = degree m v +
      (if v=0 then DiamondChainTransfer.bit (s (if k=0 then 2 else 18))
       else if v=2 then DiamondChainTransfer.bit (s (if k=0 then 0 else 18+4*(k-1)+3))
       else 0) := by
  have hf : (nbr v).filter s = (nbr v).filter (selected m) := by
    apply filters_agree _ m s ha
    intro x hx
    exact core_nbr_bound v x hv hx
  simp only [graphDegree, diamondNeighbors, if_pos hv, filter_append', hf,
    List.length_append, degree]
  by_cases h0 : v=0
  · subst v
    simp only [if_true, singleton_count]
  · by_cases h2 : v=2
    · subst v
      simp only [show ¬ (2 : Nat) = 0 by decide, if_false, if_true, singleton_count]
    · simp only [if_neg h0, if_neg h2, List.filter_nil, List.length_nil, Nat.add_zero]

theorem graph_core_regular (k m : Nat) (s : Nat → Bool) (ha : coreAgree m s)
    (hr : graphRegular k s) :
    DiamondChainTransfer.coreRegular m (s (if k=0 then 2 else 18))
      (s (if k=0 then 0 else 18+4*(k-1)+3)) := by
  intro v hv hs
  have hchosen : s v = true := by rw [ha v hv]; exact hs
  have hdeg := hr v (by omega) hchosen
  rw [core_degree k m v s hv ha] at hdeg
  exact hdeg

open DiamondChainTransfer

theorem three_count (s : Nat → Bool) (a b c : Nat) :
    ([a,b,c].filter s).length = bit (s a) + bit (s b) + bit (s c) := by
  cases ha : s a <;> cases hb : s b <;> cases hc : s c <;>
    simp [List.filter, bit, ha, hb, hc]

def graphTile (s : Nat → Bool) (i : Nat) : Tile :=
  ⟨s (18+4*i), s (18+4*i+1), s (18+4*i+2), s (18+4*i+3)⟩

theorem graph_tile_valid (k i : Nat) (s : Nat → Bool) (hi : i < k)
    (hr : graphRegular k s) : tileValid (graphTile s i) := by
  intro hs
  have h := hr (18+4*i+1) (by omega) hs
  simp only [graphDegree, tile1 k i hi, three_count] at h
  exact h

def graphTileSum (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => graphTileSum s k + tileCount (graphTile s k)

theorem graph_tiles_prefix (k n : Nat) (s : Nat → Bool) (hn : n ≤ k)
    (hr : graphRegular k s) : graphTileSum s n ≤ 3*n := by
  induction n with
  | zero => simp [graphTileSum]
  | succ n ih =>
    have hu := tile_upper (graphTile s n) (graph_tile_valid k n s (by omega) hr)
    have hb := ih (by omega)
    simp only [graphTileSum]
    omega

theorem graph_tiles_upper (k : Nat) (s : Nat → Bool) (hr : graphRegular k s) :
    graphTileSum s k ≤ 3*k := graph_tiles_prefix k k s (by omega) hr

def maskSelection (m : Nat) (v : Nat) : Bool := m.testBit v
def lowCoreMask (m : Nat) : Nat := m % 262144

theorem low_mask_bound (m : Nat) : lowCoreMask m < 262144 := by
  exact Nat.mod_lt m (by decide)

theorem low_mask_agree (m : Nat) : coreAgree (lowCoreMask m) (maskSelection m) := by
  intro v hv
  have h := Nat.testBit_mod_two_pow m 18 v
  simp [lowCoreMask, maskSelection, selected, hv] at h ⊢
  exact h.symm

theorem graph_upper (k : Nat) (s : Nat → Bool) (m : Nat)
    (hm : m < 262144) (ha : coreAgree m s) (hr : graphRegular k s) :
    count m + graphTileSum s k ≤ 11 + 3*k := by
  have hc := core_upper m hm (regular_core_admissible m _ _ (graph_core_regular k m s ha hr))
  have ht := graph_tiles_upper k s hr
  omega

theorem mask_graph_upper (k fullMask : Nat) (hr : graphRegular k (maskSelection fullMask)) :
    count (lowCoreMask fullMask) + graphTileSum (maskSelection fullMask) k ≤ 11 + 3*k :=
  graph_upper k _ _ (low_mask_bound fullMask) (low_mask_agree fullMask) hr
def encodeCore (s : Nat → Bool) : Nat :=
  (Bool.toNat (s 0) <<< 0) ||| (Bool.toNat (s 1) <<< 1) ||| (Bool.toNat (s 2) <<< 2) ||| (Bool.toNat (s 3) <<< 3) ||| (Bool.toNat (s 4) <<< 4) ||| (Bool.toNat (s 5) <<< 5) ||| (Bool.toNat (s 6) <<< 6) ||| (Bool.toNat (s 7) <<< 7) ||| (Bool.toNat (s 8) <<< 8) ||| (Bool.toNat (s 9) <<< 9) ||| (Bool.toNat (s 10) <<< 10) ||| (Bool.toNat (s 11) <<< 11) ||| (Bool.toNat (s 12) <<< 12) ||| (Bool.toNat (s 13) <<< 13) ||| (Bool.toNat (s 14) <<< 14) ||| (Bool.toNat (s 15) <<< 15) ||| (Bool.toNat (s 16) <<< 16) ||| (Bool.toNat (s 17) <<< 17)

theorem encode_core_agree (s : Nat → Bool) : coreAgree (lowCoreMask (encodeCore s)) s := by
  intro v hv
  have h := low_mask_agree (encodeCore s) v hv
  rw [← h]
  change s v = (encodeCore s).testBit v
  have hvset : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 := by omega
  rcases hvset with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  all_goals subst v <;> simp only [encodeCore, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_bool_to_nat] <;> simp

theorem arbitrary_graph_upper (k : Nat) (s : Nat → Bool) (hr : graphRegular k s) :
    count (lowCoreMask (encodeCore s)) + graphTileSum s k ≤ 11 + 3*k :=
  graph_upper k s _ (low_mask_bound _) (encode_core_agree s) hr

theorem all_core_agree (xs : List Nat) (m : Nat) (s : Nat → Bool)
    (ha : coreAgree m s) (hb : ∀ x ∈ xs, x < 18) :
    xs.all s = xs.all (selected m) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < 18 := hb x (by simp)
    have ht : ∀ y ∈ xs, y < 18 := by
      intro y hy
      exact hb y (by simp [hy])
    simp [List.all, ha x hx, ih ht]

def graphBad (k : Nat) (s : Nat → Bool) (v : Nat) : Bool :=
  !(s v) && (diamondNeighbors k v).all s

def graphCoreBad (k : Nat) (s : Nat → Bool) (v : Nat) : Bool :=
  (v != 0) && (v != 2) && graphBad k s v

theorem core_bad_eq (k m v : Nat) (s : Nat → Bool) (hv : v < 18)
    (ha : coreAgree m s) : graphCoreBad k s v = bad m v := by
  by_cases h0 : v=0
  · subst v; simp [graphCoreBad, bad]
  · by_cases h2 : v=2
    · subst v; simp [graphCoreBad, bad]
    · have hall : (nbr v).all s = (nbr v).all (selected m) := by
        apply all_core_agree _ m s ha
        intro x hx
        exact core_nbr_bound v x hv hx
      simp [graphCoreBad, graphBad, bad, diamondNeighbors, hv, h0, h2,
        ha v hv, hall, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem bad_filters_equal (k m : Nat) (s : Nat → Bool) (ha : coreAgree m s)
    (xs : List Nat) (hb : ∀ v ∈ xs, v < 18) :
    xs.filter (graphCoreBad k s) = xs.filter (bad m) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v < 18 := hb v (by simp)
    have hs : ∀ v ∈ vs, v < 18 := by
      intro x hx
      exact hb x (by simp [hx])
    simp [List.filter, core_bad_eq k m v s hv ha, ih hs]

theorem bad_counts_equal (k m : Nat) (s : Nat → Bool) (ha : coreAgree m s) :
    (verts.filter (graphCoreBad k s)).length = badCount m := by
  unfold badCount
  rw [bad_filters_equal k m s ha verts (by
    intro v hv
    exact vertices_bound v hv)]

theorem graph_maximum_bad (k m : Nat) (s : Nat → Bool)
    (hm : m < 262144) (ha : coreAgree m s) (hr : graphRegular k s)
    (hmax : count m + graphTileSum s k = 11+3*k) :
    2 ≤ (verts.filter (graphCoreBad k s)).length := by
  have hc := core_upper m hm (regular_core_admissible m _ _ (graph_core_regular k m s ha hr))
  have ht := graph_tiles_upper k s hr
  have h : count m = 11 := by omega
  have hb := core_bad m hm (regular_core_admissible m _ _ (graph_core_regular k m s ha hr)) h
  simpa [bad_counts_equal k m s ha] using hb

theorem range_loop_append (n : Nat) (xs : List Nat) :
    List.range.loop n xs = List.range.loop n [] ++ xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [List.range.loop]
    rw [ih (n :: xs), ih [n]]
    simp [List.append_assoc]

theorem range_succ (n : Nat) : List.range (n+1) = List.range n ++ [n] := by
  change List.range.loop (n+1) [] = List.range.loop n [] ++ [n]
  simp only [List.range.loop]
  exact range_loop_append n [n]

def prefixCount (s : Nat → Bool) (n : Nat) : Nat := ((List.range n).filter s).length

theorem prefix_succ (s : Nat → Bool) (n : Nat) :
    prefixCount s (n+1) = prefixCount s n + bit (s n) := by
  simp only [prefixCount, range_succ, filter_append', List.length_append, singleton_count]

def graphCount (k : Nat) (s : Nat → Bool) : Nat := prefixCount s (18+4*k)

theorem graph_count_decomposition (k m : Nat) (s : Nat → Bool) (ha : coreAgree m s) :
    graphCount k s = count m + graphTileSum s k := by
  induction k with
  | zero =>
    have hf : verts.filter s = verts.filter (selected m) := by
      apply filters_agree verts m s ha
      intro v hv
      exact vertices_bound v hv
    simpa [graphCount, prefixCount, verts, count, graphTileSum] using congrArg List.length hf
  | succ k ih =>
    have hn : 18+4*(k+1) = (((18+4*k)+1)+1)+1+1 := by omega
    simp only [graphCount] at ih ⊢
    rw [hn, prefix_succ, prefix_succ, prefix_succ, prefix_succ, ih]
    simp [graphTileSum, tileCount, graphTile]
    omega

theorem graph_actual_upper (k : Nat) (s : Nat → Bool) (hr : graphRegular k s) :
    graphCount k s ≤ 11+3*k := by
  let m := lowCoreMask (encodeCore s)
  have ha : coreAgree m s := encode_core_agree s
  rw [graph_count_decomposition k m s ha]
  exact graph_upper k s m (low_mask_bound _) ha hr

theorem graph_actual_maximum_bad (k : Nat) (s : Nat → Bool) (hr : graphRegular k s)
    (hmax : graphCount k s = 11+3*k) :
    2 ≤ (verts.filter (graphCoreBad k s)).length := by
  let m := lowCoreMask (encodeCore s)
  have ha : coreAgree m s := encode_core_agree s
  apply graph_maximum_bad k m s (low_mask_bound _) ha hr
  simpa [graph_count_decomposition k m s ha] using hmax

def witnessSelection (v : Nat) : Bool :=
  if v < 18 then selected witnessMask v else (v-18)%4 != 3

theorem witness_agree : coreAgree witnessMask witnessSelection := by
  intro v hv
  simp [witnessSelection, hv]

theorem witness_tile (i : Nat) :
    witnessSelection (18+4*i)=true ∧ witnessSelection (18+4*i+1)=true ∧
    witnessSelection (18+4*i+2)=true ∧ witnessSelection (18+4*i+3)=false := by
  have h0 : (18+4*i-18)%4=0 := by omega
  have h1 : (18+4*i+1-18)%4=1 := by omega
  have h2 : (18+4*i+2-18)%4=2 := by omega
  have h3 : (18+4*i+3-18)%4=3 := by omega
  have hv0 : ¬ (18+4*i < 18) := by omega
  have hv1 : ¬ (18+4*i+1 < 18) := by omega
  have hv2 : ¬ (18+4*i+2 < 18) := by omega
  have hv3 : ¬ (18+4*i+3 < 18) := by omega
  simp only [witnessSelection, if_neg hv0, if_neg hv1, if_neg hv2, if_neg hv3,
    h0,h1,h2,h3]
  decide

theorem witness_core_regular_graph (k v : Nat) (hv : v < 18)
    (hs : witnessSelection v = true) : graphDegree k witnessSelection v = 2 := by
  rw [core_degree k witnessMask v witnessSelection hv witness_agree]
  have hreg := witness_core_regular
    (witnessSelection (if k=0 then 2 else 18))
    (witnessSelection (if k=0 then 0 else 18+4*(k-1)+3)) v hv
  apply hreg
  simpa [witness_agree v hv] using hs

theorem witness_tile_previous (i : Nat) :
    witnessSelection (if i=0 then 0 else 18+4*(i-1)+3) = false := by
  by_cases hi : i=0
  · simp [hi,witnessSelection,selected,witnessMask]
  · simp only [if_neg hi]
    exact (witness_tile (i-1)).2.2.2

theorem witness_tile_regular_graph (k i j : Nat) (hi : i<k) (hj : j<4)
    (hs : witnessSelection (18+4*i+j) = true) :
    graphDegree k witnessSelection (18+4*i+j) = 2 := by
  have hw := witness_tile i
  have hjc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases hjc with hj|hj|hj|hj <;> subst j
  · simp only [Nat.add_zero, graphDegree, tile0 k i hi, three_count]
    simp [hw.2.1, hw.2.2.1, witness_tile_previous i, bit]
  · simp only [graphDegree, tile1 k i hi, three_count]
    simp [hw.1, hw.2.2.1, hw.2.2.2, bit]
  · simp only [graphDegree, tile2 k i hi, three_count]
    simp [hw.1, hw.2.1, hw.2.2.2, bit]
  · simp [hw.2.2.2] at hs

theorem witness_graph_regular (k : Nat) : graphRegular k witnessSelection := by
  intro v hv hs
  by_cases hc : v<18
  · exact witness_core_regular_graph k v hc hs
  · let i := (v-18)/4
    let j := (v-18)%4
    have hi : i<k := by dsimp [i]; omega
    have hj : j<4 := by dsimp [j]; omega
    have he : v=18+4*i+j := by dsimp [i,j]; omega
    rw [he] at hs ⊢
    exact witness_tile_regular_graph k i j hi hj hs

theorem witness_tile_sum (k : Nat) : graphTileSum witnessSelection k=3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := witness_tile k
    simp only [graphTileSum, ih, tileCount, graphTile]
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2, bit]
    omega

theorem witness_graph_count (k : Nat) : graphCount k witnessSelection = 11+3*k := by
  rw [graph_count_decomposition k witnessMask witnessSelection witness_agree,
    witness_tile_sum]
  have h := witness_core.2.1
  omega

theorem exact_graph_optimum_and_bad (k : Nat) :
    (∀ s, graphRegular k s → graphCount k s ≤ 11+3*k) ∧
    (∃ s, graphRegular k s ∧ graphCount k s = 11+3*k) ∧
    (∀ s, graphRegular k s → graphCount k s = 11+3*k →
      2 ≤ (verts.filter (graphCoreBad k s)).length) := by
  exact ⟨graph_actual_upper k, ⟨witnessSelection, witness_graph_regular k,
    witness_graph_count k⟩, graph_actual_maximum_bad k⟩

theorem coordinates (k v : Nat) (hlo : 18 ≤ v) (hhi : v < 18+4*k) :
    ∃ i j, i < k ∧ j < 4 ∧ v = 18+4*i+j := by
  refine ⟨(v-18)/4, (v-18)%4, ?_, ?_, ?_⟩ <;> omega

theorem neighbor_count_three (k v : Nat) (hv : v < 18+4*k) :
    (diamondNeighbors k v).length = 3 := by
  by_cases hc : v<18
  · have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨
      v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 := by omega
    rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      subst v <;> simp [diamondNeighbors,nbr]
  · obtain ⟨i,j,hi,hj,he⟩ := coordinates k v (by omega) hv
    have hjc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hjc with h|h|h|h <;> subst j <;> rw [he] <;>
      simp [tile0 k i hi, tile1 k i hi, tile2 k i hi, tile3 k i hi]

def neighborhoodGood (k v : Nat) : Prop :=
  match diamondNeighbors k v with
  | [a,b,c] => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ v ∧ b ≠ v ∧ c ≠ v ∧
      a < 18+4*k ∧ b < 18+4*k ∧ c < 18+4*k
  | _ => False

theorem neighborhood_good (k v : Nat) (hv : v < 18+4*k) : neighborhoodGood k v := by
  by_cases hc : v<18
  · have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨
      v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 := by omega
    by_cases hk : k=0
    all_goals
      rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
        subst v <;> simp [neighborhoodGood,diamondNeighbors,nbr,hk] <;> omega
  · obtain ⟨i,j,hi,hj,he⟩ := coordinates k v (by omega) hv
    have hjc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hjc with h|h|h|h <;> subst j <;> rw [he]
    · simp only [Nat.add_zero, neighborhoodGood, tile0 k i hi]
      by_cases h0 : i=0 <;> simp [h0] <;> omega
    · simp only [neighborhoodGood, tile1 k i hi]; omega
    · simp only [neighborhoodGood, tile2 k i hi]; omega
    · simp only [neighborhoodGood, tile3 k i hi]
      by_cases he : i+1=k <;> simp [he] <;> omega

def coreSymCheck : Bool := verts.all fun v =>
  (nbr v).all fun u => (nbr u).any fun w => w == v

theorem core_sym_check : coreSymCheck = true := by decide

theorem core_symmetric (v u : Nat) (hv : v < 18) (hu : u ∈ nbr v) : v ∈ nbr u := by
  have hv' : v ∈ verts := mem_range_loop 18 v [] hv
  have h := (List.all_eq_true.mp core_sym_check) v hv'
  have h' := (List.all_eq_true.mp h) u hu
  obtain ⟨w,hw,he⟩ := List.any_eq_true.mp h'
  have he' : w=v := by simpa using he
  simpa [he'] using hw

theorem mem_append' (x : Nat) (xs ys : List Nat) :
    x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp
  | cons y xs ih => simp [ih, or_assoc]

theorem core_edge_in_graph (k v u : Nat) (hv : v < 18) (hu : u ∈ nbr v) :
    u ∈ diamondNeighbors k v := by
  simp only [diamondNeighbors, if_pos hv, mem_append']
  exact Or.inl hu

theorem graph_symmetric_core (k v u : Nat) (hv : v < 18)
    (hu : u ∈ diamondNeighbors k v) : v ∈ diamondNeighbors k u := by
  simp only [diamondNeighbors, if_pos hv, mem_append'] at hu
  rcases hu with hu | hu
  · have hb := core_nbr_bound v u hv hu
    exact core_edge_in_graph k u v hb (core_symmetric v u hv hu)
  · by_cases h0 : v=0
    · subst v
      simp only [if_true, List.mem_cons, List.not_mem_nil, or_false] at hu
      subst u
      by_cases hk : k=0
      · subst k; simp [diamondNeighbors,nbr]
      · have hi : 0<k := by omega
        simp only [if_neg hk, tile0 k 0 hi]
        simp
    · by_cases h2 : v=2
      · subst v
        simp only [show ¬ (2:Nat)=0 by decide, if_false, if_true,
          List.mem_cons,List.not_mem_nil,or_false] at hu
        subst u
        by_cases hk : k=0
        · subst k; simp [diamondNeighbors,nbr]
        · have hi : k-1<k := by omega
          have he : k-1+1=k := by omega
          simp only [if_neg hk, tile3 k (k-1) hi, if_pos he]
          simp
      · simp [h0,h2] at hu

theorem graph_symmetric_tile (k i j u : Nat) (hi : i<k) (hj : j<4)
    (hu : u ∈ diamondNeighbors k (18+4*i+j)) :
    18+4*i+j ∈ diamondNeighbors k u := by
  have hjc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases hjc with h|h|h|h <;> subst j
  · simp only [Nat.add_zero, tile0 k i hi, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
    rcases hu with hu|hu|hu
    · subst u; simp [tile1 k i hi]
    · subst u; simp [tile2 k i hi]
    · subst u
      by_cases h0 : i=0
      · subst i
        have hk : k ≠ 0 := by omega
        simp [diamondNeighbors,nbr,hk]
      · have hp : i-1<k := by omega
        have hlast : i-1+1 ≠ k := by omega
        have he : 18+4*(i-1+1)=18+4*i := by omega
        simp only [if_neg h0, tile3 k (i-1) hp, if_neg hlast, he]
        simp
  · simp only [tile1 k i hi, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu|hu|hu
    · subst u; simp [tile0 k i hi]
    · subst u; simp [tile2 k i hi]
    · subst u; simp [tile3 k i hi]
  · simp only [tile2 k i hi, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu|hu|hu
    · subst u; simp [tile0 k i hi]
    · subst u; simp [tile1 k i hi]
    · subst u; simp [tile3 k i hi]
  · simp only [tile3 k i hi, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu|hu|hu
    · subst u; simp [tile1 k i hi]
    · subst u; simp [tile2 k i hi]
    · subst u
      by_cases he : i+1=k
      · have hk : k ≠ 0 := by omega
        have he' : k-1=i := by omega
        simp [he,diamondNeighbors,nbr,hk,he']
      · have hn : i+1<k := by omega
        have hn0 : i+1 ≠ 0 := by omega
        have hp : i+1-1=i := by omega
        simp only [if_neg he, tile0 k (i+1) hn, if_neg hn0, hp]
        simp

theorem graph_symmetric (k v u : Nat) (hv : v < 18+4*k)
    (hu : u ∈ diamondNeighbors k v) : v ∈ diamondNeighbors k u := by
  by_cases hc : v<18
  · exact graph_symmetric_core k v u hc hu
  · obtain ⟨i,j,hi,hj,he⟩ := coordinates k v (by omega) hv
    rw [he] at hu ⊢
    exact graph_symmetric_tile k i j u hi hj hu

inductive Reach (k : Nat) : Nat → Nat → Prop
  | refl (v : Nat) : Reach k v v
  | step {v u w : Nat} : u ∈ diamondNeighbors k v → Reach k u w → Reach k v w

theorem core_reach_0 (k : Nat) : Reach k 0 0 := Reach.refl 0

theorem core_reach_1 (k : Nat) : Reach k 1 0 := by
  exact Reach.step (core_edge_in_graph k 1 0 (by decide) (by decide)) (core_reach_0 k)

theorem core_reach_3 (k : Nat) : Reach k 3 0 := by
  exact Reach.step (core_edge_in_graph k 3 0 (by decide) (by decide)) (core_reach_0 k)

theorem core_reach_2 (k : Nat) : Reach k 2 0 := by
  exact Reach.step (core_edge_in_graph k 2 1 (by decide) (by decide)) (core_reach_1 k)

theorem core_reach_5 (k : Nat) : Reach k 5 0 := by
  exact Reach.step (core_edge_in_graph k 5 3 (by decide) (by decide)) (core_reach_3 k)

theorem core_reach_4 (k : Nat) : Reach k 4 0 := by
  exact Reach.step (core_edge_in_graph k 4 2 (by decide) (by decide)) (core_reach_2 k)

theorem core_reach_7 (k : Nat) : Reach k 7 0 := by
  exact Reach.step (core_edge_in_graph k 7 5 (by decide) (by decide)) (core_reach_5 k)

theorem core_reach_6 (k : Nat) : Reach k 6 0 := by
  exact Reach.step (core_edge_in_graph k 6 4 (by decide) (by decide)) (core_reach_4 k)

theorem core_reach_10 (k : Nat) : Reach k 10 0 := by
  exact Reach.step (core_edge_in_graph k 10 7 (by decide) (by decide)) (core_reach_7 k)

theorem core_reach_11 (k : Nat) : Reach k 11 0 := by
  exact Reach.step (core_edge_in_graph k 11 7 (by decide) (by decide)) (core_reach_7 k)

theorem core_reach_8 (k : Nat) : Reach k 8 0 := by
  exact Reach.step (core_edge_in_graph k 8 6 (by decide) (by decide)) (core_reach_6 k)

theorem core_reach_9 (k : Nat) : Reach k 9 0 := by
  exact Reach.step (core_edge_in_graph k 9 6 (by decide) (by decide)) (core_reach_6 k)

theorem core_reach_13 (k : Nat) : Reach k 13 0 := by
  exact Reach.step (core_edge_in_graph k 13 11 (by decide) (by decide)) (core_reach_11 k)

theorem core_reach_12 (k : Nat) : Reach k 12 0 := by
  exact Reach.step (core_edge_in_graph k 12 9 (by decide) (by decide)) (core_reach_9 k)

theorem core_reach_15 (k : Nat) : Reach k 15 0 := by
  exact Reach.step (core_edge_in_graph k 15 13 (by decide) (by decide)) (core_reach_13 k)

theorem core_reach_14 (k : Nat) : Reach k 14 0 := by
  exact Reach.step (core_edge_in_graph k 14 12 (by decide) (by decide)) (core_reach_12 k)

theorem core_reach_16 (k : Nat) : Reach k 16 0 := by
  exact Reach.step (core_edge_in_graph k 16 15 (by decide) (by decide)) (core_reach_15 k)

theorem core_reach_17 (k : Nat) : Reach k 17 0 := by
  exact Reach.step (core_edge_in_graph k 17 15 (by decide) (by decide)) (core_reach_15 k)

theorem core_reachable (k v : Nat) (hv : v < 18) : Reach k v 0 := by
  have h : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 := by omega
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  all_goals subst v
  all_goals first | exact core_reach_0 k | exact core_reach_1 k | exact core_reach_2 k | exact core_reach_3 k | exact core_reach_4 k | exact core_reach_5 k | exact core_reach_6 k | exact core_reach_7 k | exact core_reach_8 k | exact core_reach_9 k | exact core_reach_10 k | exact core_reach_11 k | exact core_reach_12 k | exact core_reach_13 k | exact core_reach_14 k | exact core_reach_15 k | exact core_reach_16 k | exact core_reach_17 k

theorem tile_a_reachable (k i : Nat) (hi : i<k) : Reach k (18+4*i) 0 := by
  induction i with
  | zero =>
    have he : 0 ∈ diamondNeighbors k (18+4*0) := by simp [tile0 k 0 hi]
    exact Reach.step he (Reach.refl 0)
  | succ i ih =>
    have hip : i<k := by omega
    have he1 : 18+4*i+3 ∈ diamondNeighbors k (18+4*(i+1)) := by
      rw [tile0 k (i+1) hi]
      simp
    have he2 : 18+4*i+1 ∈ diamondNeighbors k (18+4*i+3) := by
      simp [tile3 k i hip]
    have he3 : 18+4*i ∈ diamondNeighbors k (18+4*i+1) := by
      simp [tile1 k i hip]
    exact Reach.step he1 (Reach.step he2 (Reach.step he3 (ih hip)))

theorem graph_connected_to_zero (k v : Nat) (hv : v < 18+4*k) : Reach k v 0 := by
  by_cases hc : v<18
  · exact core_reachable k v hc
  · obtain ⟨i,j,hi,hj,he⟩ := coordinates k v (by omega) hv
    have hjc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hjc with h|h|h|h <;> subst j <;> rw [he]
    · simpa using tile_a_reachable k i hi
    · apply Reach.step (u := 18+4*i)
      · simp [tile1 k i hi]
      · exact tile_a_reachable k i hi
    · apply Reach.step (u := 18+4*i)
      · simp [tile2 k i hi]
      · exact tile_a_reachable k i hi
    · apply Reach.step (u := 18+4*i+1)
      · simp [tile3 k i hi]
      · apply Reach.step (u := 18+4*i)
        · simp [tile1 k i hi]
        · exact tile_a_reachable k i hi

theorem neighbor_in_bounds (k v u : Nat) (hv : v < 18+4*k)
    (hu : u ∈ diamondNeighbors k v) : u < 18+4*k := by
  have hg := neighborhood_good k v hv
  unfold neighborhoodGood at hg
  generalize hn : diamondNeighbors k v = ns at hg hu
  cases ns with
  | nil => simp at hu
  | cons a rest =>
    cases rest with
    | nil => simp at hg
    | cons b rest =>
      cases rest with
      | nil => simp at hg
      | cons c rest =>
        cases rest with
        | nil =>
          simp only at hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with hu|hu|hu <;> subst u <;> omega
        | cons d rest => simp at hg

theorem reach_trans (k a b c : Nat) (hab : Reach k a b) (hbc : Reach k b c) : Reach k a c := by
  induction hab with
  | refl => exact hbc
  | step he hp ih => exact Reach.step he (ih hbc)

theorem reach_reverse (k a b : Nat) (hab : Reach k a b) (ha : a < 18+4*k) : Reach k b a := by
  induction hab with
  | refl => exact Reach.refl _
  | @step v u w he hp ih =>
    have hu : u < 18+4*k := neighbor_in_bounds k v u ha he
    have hrev : v ∈ diamondNeighbors k u := graph_symmetric k v u ha he
    exact reach_trans k w u v (ih hu) (Reach.step hrev (Reach.refl v))

theorem graph_connected (k v u : Nat) (hv : v < 18+4*k) (hu : u < 18+4*k) : Reach k v u := by
  have hv0 := graph_connected_to_zero k v hv
  have hu0 := graph_connected_to_zero k u hu
  exact reach_trans k v 0 u hv0 (reach_reverse k u 0 hu0 hu)

theorem range_length (n : Nat) : (List.range n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [range_succ]; simp [List.length_append, ih]

theorem range_member_bound (n v : Nat) (hv : v ∈ List.range n) : v<n := by
  induction n with
  | zero => simp [List.range, List.range.loop] at hv
  | succ n ih =>
    rw [range_succ] at hv
    rw [mem_append'] at hv
    rcases hv with hv|hv
    · have h := ih hv; omega
    · simp at hv; omega

def unique : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ unique xs

theorem unique_append_single (xs : List Nat) (v : Nat) (hx : unique xs) (hv : v ∉ xs) :
    unique (xs ++ [v]) := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    simp only [unique] at hx
    have hnv : v ≠ x := by intro he; subst v; exact hv (by simp)
    have hnt : v ∉ xs := by intro h; exact hv (by simp [h])
    have htail := ih hx.2 hnt
    simp only [List.cons_append, unique]
    constructor
    · intro hm
      have hm' := (mem_append' x xs [v]).mp hm
      rcases hm' with hm'|hm'
      · exact hx.1 hm'
      · have he : x=v := by simpa using hm'
        exact hnv he.symm
    · exact htail

theorem range_unique (n : Nat) : unique (List.range n) := by
  induction n with
  | zero => simp [List.range,List.range.loop,unique]
  | succ n ih =>
    rw [range_succ]
    apply unique_append_single _ n ih
    intro h
    have hbound := range_member_bound n n h
    omega

theorem filter_unique (xs : List Nat) (p : Nat → Bool) (hx : unique xs) :
    unique (xs.filter p) := by
  induction xs with
  | nil => simp [List.filter,unique]
  | cons x xs ih =>
    simp only [unique] at hx
    have ht := ih hx.2
    cases hp : p x with
    | false => simpa [List.filter,hp] using ht
    | true =>
      simp only [List.filter,hp,unique]
      constructor
      · intro hmem
        exact hx.1 (List.mem_filter.mp hmem).1
      · exact ht

theorem two_unique_members (xs : List Nat) (hu : unique xs) (hl : 2 ≤ xs.length) :
    ∃ a b, a ∈ xs ∧ b ∈ xs ∧ a ≠ b := by
  cases xs with
  | nil => simp at hl
  | cons a rest =>
    cases rest with
    | nil => simp at hl
    | cons b rest =>
      have hn : a ∉ b :: rest := (show a ∉ b :: rest ∧ unique (b :: rest) from hu).1
      have hab : a ≠ b := by intro he; subst b; exact hn (by simp)
      exact ⟨a,b,by simp,by simp,hab⟩

theorem two_distinct_graph_bad (k : Nat) (s : Nat → Bool) (hr : graphRegular k s)
    (hmax : graphCount k s = 11+3*k) :
    ∃ a b, a ≠ b ∧ a < 18 ∧ b < 18 ∧ graphBad k s a = true ∧ graphBad k s b = true := by
  have hl := graph_actual_maximum_bad k s hr hmax
  have hu : unique (verts.filter (graphCoreBad k s)) :=
    filter_unique verts (graphCoreBad k s) (range_unique 18)
  obtain ⟨a,b,ha,hb,hab⟩ := two_unique_members _ hu hl
  have ha' := List.mem_filter.mp ha
  have hb' := List.mem_filter.mp hb
  have hba : graphBad k s a = true := by
    have h := ha'.2
    simp [graphCoreBad] at h
    exact h.2
  have hbb : graphBad k s b = true := by
    have h := hb'.2
    simp [graphCoreBad] at h
    exact h.2
  exact ⟨a,b,hab,vertices_bound a ha'.1,vertices_bound b hb'.1,hba,hbb⟩

theorem graph_vertex_count (k : Nat) : (List.range (18+4*k)).length = 18+4*k :=
  range_length (18+4*k)

theorem complete_diamond_chain_theorem (k : Nat) :
    (List.range (18+4*k)).length = 18+4*k ∧ unique (List.range (18+4*k)) ∧
    (∀ v, v < 18+4*k → neighborhoodGood k v) ∧
    (∀ v u, v < 18+4*k → u ∈ diamondNeighbors k v → v ∈ diamondNeighbors k u) ∧
    (∀ v u, v < 18+4*k → u < 18+4*k → Reach k v u) ∧
    (∀ s, graphRegular k s → graphCount k s ≤ 11+3*k) ∧
    (∃ s, graphRegular k s ∧ graphCount k s = 11+3*k) ∧
    (∀ s, graphRegular k s → graphCount k s = 11+3*k →
      ∃ a b, a ≠ b ∧ a < 18 ∧ b < 18 ∧ graphBad k s a = true ∧ graphBad k s b = true) := by
  exact ⟨graph_vertex_count k, range_unique _, neighborhood_good k, graph_symmetric k, graph_connected k,
    graph_actual_upper k, ⟨witnessSelection, witness_graph_regular k, witness_graph_count k⟩,
    two_distinct_graph_bad k⟩

#print axioms complete_diamond_chain_theorem
#print axioms graph_connected
#print axioms graph_symmetric
#print axioms neighborhood_good
#print axioms exact_graph_optimum_and_bad
end DiamondGraphBridge

