import DiamondCore
namespace DiamondChainTransfer
open DiamondChainCore
set_option maxHeartbeats 0

def bit (b : Bool) : Nat := if b then 1 else 0

def coreRegular (m : Nat) (left right : Bool) : Prop :=
  ∀ v, v < 18 → selected m v = true →
    degree m v + (if v = 0 then bit left else if v = 2 then bit right else 0) = 2

theorem vertices_bound (v : Nat) (hv : v ∈ verts) : v < 18 := by
  simp [verts, List.range, List.range.loop] at hv
  omega

theorem regular_core_admissible (m : Nat) (left right : Bool)
    (h : coreRegular m left right) : admissible m = true := by
  unfold admissible
  apply List.all_eq_true.mpr
  intro v hv
  by_cases hs : selected m v = true
  · have hd := h v (vertices_bound v hv) hs
    by_cases h0 : v = 0
    · subst v
      cases left <;> simp_all [bit] <;> omega
    · by_cases h2 : v = 2
      · subst v
        cases right <;> simp_all [bit] <;> omega
      · simp [h0, h2, bit] at hd
        simp [h0, h2, hs, hd]
  · have hf : selected m v = false := by cases hx : selected m v <;> simp_all
    simp [hf]

structure Tile where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def tileCount (t : Tile) : Nat := bit t.a + bit t.b + bit t.c + bit t.d
def tileValid (t : Tile) : Prop := t.b = true → bit t.a + bit t.c + bit t.d = 2

theorem tile_upper (t : Tile) (h : tileValid t) : tileCount t ≤ 3 := by
  cases t with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp_all [tileValid, tileCount, bit]

def tileSum : List Tile → Nat
  | [] => 0
  | t :: ts => tileCount t + tileSum ts

theorem tile_sum_upper (ts : List Tile) (h : ∀ t ∈ ts, tileValid t) :
    tileSum ts ≤ 3 * ts.length := by
  induction ts with
  | nil => simp [tileSum]
  | cons t ts ih =>
    have ht : tileValid t := h t (by simp)
    have hrs : ∀ x ∈ ts, tileValid x := by
      intro x hx
      exact h x (by simp [hx])
    have hu := tile_upper t ht
    have hr := ih hrs
    simp only [tileSum, List.length_cons]
    omega

theorem conditional_upper (m : Nat) (hm : m < 262144) (ha : admissible m = true)
    (ts : List Tile) (ht : ∀ t ∈ ts, tileValid t) :
    count m + tileSum ts ≤ 11 + 3 * ts.length := by
  have hc := core_upper m hm ha
  have hs := tile_sum_upper ts ht
  omega

theorem conditional_maximum_bad (m : Nat) (hm : m < 262144) (ha : admissible m = true)
    (ts : List Tile) (ht : ∀ t ∈ ts, tileValid t)
    (hmax : count m + tileSum ts = 11 + 3 * ts.length) :
    2 ≤ badCount m := by
  have hc := core_upper m hm ha
  have hs := tile_sum_upper ts ht
  have he : count m = 11 := by omega
  exact core_bad m hm ha he

def goodTile : Tile := ⟨true, true, true, false⟩
def witnessMask : Nat := 128496

theorem witness_core : admissible witnessMask = true ∧ count witnessMask = 11 ∧
    2 ≤ badCount witnessMask := by decide

theorem good_tile : tileValid goodTile ∧ tileCount goodTile = 3 := by
  simp [tileValid, goodTile, tileCount, bit]

theorem replicate_sum (k : Nat) : tileSum (List.replicate k goodTile) = 3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change tileCount goodTile + tileSum (List.replicate k goodTile) = 3*(k+1)
    rw [ih, good_tile.2]
    omega

theorem abstract_witness (k : Nat) :
    count witnessMask + tileSum (List.replicate k goodTile) = 11 + 3*k := by
  rw [replicate_sum]
  have h := witness_core.2.1
  omega

def tileRegular (t : Tile) (previous following : Bool) : Prop :=
  (t.a = true → bit t.b + bit t.c + bit previous = 2) ∧
  (t.b = true → bit t.a + bit t.c + bit t.d = 2) ∧
  (t.c = true → bit t.a + bit t.b + bit t.d = 2) ∧
  (t.d = true → bit t.b + bit t.c + bit following = 2)

def tilesRegular (previous right : Bool) : List Tile → Prop
  | [] => True
  | t :: ts =>
    tileRegular t previous (match ts with | [] => right | next :: _ => next.a) ∧
    tilesRegular t.d right ts

def leftEnd (m : Nat) : List Tile → Bool
  | [] => selected m 2
  | t :: _ => t.a

def rightEnd (m : Nat) (ts : List Tile) : Bool :=
  match ts.reverse with
  | [] => selected m 0
  | t :: _ => t.d

def chainRegular (m : Nat) (ts : List Tile) : Prop :=
  coreRegular m (leftEnd m ts) (rightEnd m ts) ∧
  tilesRegular (selected m 0) (selected m 2) ts

theorem all_tiles_valid (previous right : Bool) (ts : List Tile)
    (h : tilesRegular previous right ts) : ∀ t ∈ ts, tileValid t := by
  induction ts generalizing previous with
  | nil => simp
  | cons t ts ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with hx | hx
    · subst x
      exact h.1.2.1
    · exact ih t.d h.2 x hx

theorem chain_upper (m : Nat) (hm : m < 262144) (ts : List Tile)
    (h : chainRegular m ts) : count m + tileSum ts ≤ 11 + 3 * ts.length := by
  apply conditional_upper m hm (regular_core_admissible m _ _ h.1) ts
  exact all_tiles_valid _ _ ts h.2

theorem chain_maximum_bad (m : Nat) (hm : m < 262144) (ts : List Tile)
    (h : chainRegular m ts) (hmax : count m + tileSum ts = 11 + 3 * ts.length) :
    2 ≤ badCount m := by
  apply conditional_maximum_bad m hm (regular_core_admissible m _ _ h.1) ts
  · exact all_tiles_valid _ _ ts h.2
  · exact hmax

theorem witness_core_regular (left right : Bool) : coreRegular witnessMask left right := by
  intro v hv hs
  have hvset : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 := by omega
  rcases hvset with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  all_goals subst v <;> simp [selected, witnessMask, degree, nbr, bit] at *
theorem good_tile_regular (following : Bool) : tileRegular goodTile false following := by
  simp [tileRegular, goodTile, bit]

theorem witness_tiles_regular (k : Nat) (right : Bool) :
    tilesRegular false right (List.replicate k goodTile) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    change tileRegular goodTile false
      (match List.replicate k goodTile with | [] => right | next :: _ => next.a) ∧
      tilesRegular false right (List.replicate k goodTile)
    exact ⟨good_tile_regular _, ih⟩

theorem chain_witness_regular (k : Nat) :
    chainRegular witnessMask (List.replicate k goodTile) := by
  constructor
  · exact witness_core_regular _ _
  · have h0 : selected witnessMask 0 = false := by decide
    have h2 : selected witnessMask 2 = false := by decide
    rw [h0, h2]
    exact witness_tiles_regular k false

theorem exact_encoded_chain (k : Nat) :
    (∀ m, m < 262144 → ∀ ts, ts.length = k → chainRegular m ts →
      count m + tileSum ts ≤ 11 + 3*k) ∧
    (∃ m ts, m < 262144 ∧ ts.length = k ∧ chainRegular m ts ∧
      count m + tileSum ts = 11 + 3*k) ∧
    (∀ m, m < 262144 → ∀ ts, ts.length = k → chainRegular m ts →
      count m + tileSum ts = 11 + 3*k → 2 ≤ badCount m) := by
  constructor
  · intro m hm ts hlen hreg
    have h := chain_upper m hm ts hreg
    simpa [hlen] using h
  constructor
  · refine ⟨witnessMask, List.replicate k goodTile, by decide, ?_, chain_witness_regular k, abstract_witness k⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      change (List.replicate k goodTile).length + 1 = k + 1
      omega
  · intro m hm ts hlen hreg hmax
    apply chain_maximum_bad m hm ts hreg
    simpa [hlen] using hmax

#print axioms conditional_upper
#print axioms conditional_maximum_bad
#print axioms abstract_witness
#print axioms exact_encoded_chain
end DiamondChainTransfer
