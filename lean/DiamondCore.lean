import Lean
namespace DiamondChainCore
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def verts : List Nat := List.range 18
def nbr : Nat → List Nat
 | 0 => [1,3]
 | 1 => [0,2,3]
 | 2 => [1,4]
 | 3 => [0,1,5]
 | 4 => [2,5,6]
 | 5 => [3,4,7]
 | 6 => [4,8,9]
 | 7 => [5,10,11]
 | 8 => [6,9,10]
 | 9 => [6,8,12]
 | 10 => [7,8,11]
 | 11 => [7,10,13]
 | 12 => [9,13,14]
 | 13 => [11,12,15]
 | 14 => [12,16,17]
 | 15 => [13,16,17]
 | 16 => [14,15,17]
 | 17 => [14,15,16]
 | _ => []
def selected (m v : Nat) : Bool := m.testBit v
def degree (m v : Nat) : Nat := ((nbr v).filter (selected m)).length
def count (m : Nat) : Nat := (verts.filter (selected m)).length
def admissible (m : Nat) : Bool := verts.all fun v => !(selected m v) || if v == 0 || v == 2 then (degree m v == 1 || degree m v == 2) else (degree m v == 2)
def bad (m v : Nat) : Bool := !(selected m v) && (v != 0) && (v != 2) && (nbr v).all (selected m)
def badCount (m : Nat) : Nat := (verts.filter (bad m)).length
def check (m : Nat) : Bool := !(admissible m) || (decide (count m ≤ 11) && (decide (count m != 11) || decide (2 ≤ badCount m)))
theorem check_all : (List.range 262144).all check = true := by native_decide
theorem mem_acc (n m : Nat) (acc : List Nat) (h : m ∈ acc) :
    m ∈ List.range.loop n acc := by
  induction n generalizing acc with
  | zero => simpa [List.range.loop] using h
  | succ n ih =>
    simp only [List.range.loop]
    apply ih
    simp [h]
theorem mem_range_loop (n m : Nat) (acc : List Nat) (h : m < n) :
    m ∈ List.range.loop n acc := by
  induction n generalizing acc with
  | zero => omega
  | succ n ih =>
    simp only [List.range.loop]
    by_cases he : m = n
    · subst m
      apply mem_acc
      simp
    · apply ih
      omega
theorem core_verified (m : Nat) (hm : m < 262144) : check m = true := by
  apply (List.all_eq_true.mp check_all) m
  exact mem_range_loop 262144 m [] hm
theorem core_upper (m : Nat) (hm : m < 262144) (ha : admissible m = true) :
    count m ≤ 11 := by
  have h := core_verified m hm
  simp [check, ha] at h
  exact h.1
theorem core_bad (m : Nat) (hm : m < 262144) (ha : admissible m = true)
    (hc : count m = 11) : 2 ≤ badCount m := by
  have h := core_verified m hm
  simp [check, ha, hc] at h
  exact h
#print axioms check_all
end DiamondChainCore
