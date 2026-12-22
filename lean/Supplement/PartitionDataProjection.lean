module

public import Supplement.PartitionDataReplay

/-!
# Projecting checked records onto the historical signature histogram

The projection is certified once per stream. Its equality compares every actual
witness's size, exponent and multiset of insertion degrees. Each subsequent anchor
uses exact integer powers on these compact multiplicities.
-/

@[expose] public section

namespace Sarkozy.Supplement.PartitionData

open Sarkozy.F3Kernel Sarkozy.Supplement.AnchorPrice

structure HistogramRow where
  size : ℕ
  exponent : ℕ
  packed : ℕ
  deriving DecidableEq, Inhabited

/-- The low six bits of a packed row give its number of nonzero multiplicities.
Each following fourteen-bit block holds the original factor index and its count. -/
def unpackGroups : ℕ → ℕ → List (FactorIndex × ℕ)
  | 0, _ => []
  | n + 1, data =>
    let ix := Nat.land data 127
    let factor := if 80 ≤ ix then (true, ix-80) else (false, ix)
    (factor, Nat.land (Nat.shiftRight data 7) 127) ::
      unpackGroups n (Nat.shiftRight data 14)

def HistogramRow.groups (row : HistogramRow) : List (FactorIndex × ℕ) :=
  unpackGroups (Nat.land row.packed 63) (Nat.shiftRight row.packed 6)

def HistogramRow.expand (row : HistogramRow) : ℕ × Profile :=
  (row.size, ⟨row.exponent, row.groups.flatMap (fun g => List.replicate g.2 g.1)⟩)

/-- Multiplicities as base-128 digits. A witness uses at most 68 factors. -/
def bagCode : List ℕ → ℕ
  | [] => 0
  | n :: ns => 128^n + bagCode ns

private def predecessors : List ℕ → List ℕ
  | [] => []
  | 0 :: ns => predecessors ns
  | (n+1) :: ns => n :: predecessors ns

private theorem predecessors_length (xs : List ℕ) : (predecessors xs).length ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    cases n <;> simp only [predecessors, List.length_cons] <;> omega

private theorem predecessors_count (xs : List ℕ) (n : ℕ) :
    (predecessors xs).count n = xs.count (n+1) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases i with
    | zero => simp [predecessors, ih]
    | succ i =>
      by_cases he : i = n
      · subst i; simp [predecessors, ih]
      · simp [predecessors, List.count_cons_of_ne, he, ih]

private theorem bagCode_split (xs : List ℕ) :
    bagCode xs = xs.count 0 + 128 * bagCode (predecessors xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases i with
    | zero => simp only [bagCode, pow_zero, List.count_cons_self, predecessors, ih]; omega
    | succ i =>
      rw [List.count_cons_of_ne (Nat.succ_ne_zero _)]
      simp only [predecessors, bagCode, pow_succ, ih]
      ring

/-- Each digit is the exact multiplicity, since the list is shorter than the radix. -/
private theorem bagCode_digit (j : ℕ) (xs : List ℕ) (hx : xs.length < 128) :
    (bagCode xs / 128^j) % 128 = xs.count j := by
  have hc : xs.count 0 < 128 := lt_of_le_of_lt (List.count_le_length) hx
  induction j generalizing xs with
  | zero => rw [pow_zero, Nat.div_one, bagCode_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  | succ j ih =>
    rw [pow_succ, Nat.mul_comm (128^j), ← Nat.div_div_eq_div_mul, bagCode_split,
        Nat.add_mul_div_left _ _ (by decide : 0 < 128), Nat.div_eq_of_lt hc, Nat.zero_add,
        ih _ ((predecessors_length xs).trans_lt hx)
          (lt_of_le_of_lt List.count_le_length ((predecessors_length xs).trans_lt hx)), predecessors_count]

def factorDigit (i : FactorIndex) : ℕ := 2*i.2 + i.1.toNat

def factorFromDigit (n : ℕ) : FactorIndex := (decide (n%2=1), n/2)

private theorem factorFromDigit_digit (i : FactorIndex) : factorFromDigit (factorDigit i) = i := by
  rcases i with ⟨b,s⟩
  cases b <;> simp [factorFromDigit, factorDigit, Nat.mul_comm]
  omega

/-- The long-list branch keeps the comparison sound for any input. Every accepted
36-vertex extraction record takes the radix branch. -/
def indexBag (xs : List FactorIndex) : Sum ℕ (List FactorIndex) :=
  if xs.length < 128 then .inl (bagCode (xs.map factorDigit)) else .inr xs

theorem indexBag_perm {xs ys : List FactorIndex} (he : indexBag xs = indexBag ys) :
    xs.Perm ys := by
  simp only [indexBag] at he
  split at he <;> split at he
  next hx hy =>
    have eq := Sum.inl.inj he
    have hmap : (xs.map factorDigit).Perm (ys.map factorDigit) := by
      apply List.perm_iff_count.mpr
      intro j
      rw [← bagCode_digit j _ (by simpa using hx), eq, bagCode_digit j _ (by simpa using hy)]
    simpa [List.map_map, Function.comp_def, factorFromDigit_digit] using hmap.map factorFromDigit
  · cases he
  · cases he
  · exact (Sum.inr.inj he) ▸ List.Perm.refl _


/-- Equality of these keys determines the exponent, size and complete factor multiset. -/
def profileKey (v : ℕ × Profile) : ℕ × ℕ × Sum ℕ (List FactorIndex) :=
  (v.1, v.2.exponent, indexBag v.2.indices)

private theorem profiles_parity (base : Bool → ℕ → ℕ) (k : ℕ) (odd : Bool) :
    ∀ (os rs : List (ℕ × Profile)), os.map profileKey = rs.map profileKey →
      paritySum os base k odd = paritySum rs base k odd
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | o :: os, r :: rs, h => by
    obtain ⟨he, hr⟩ := List.cons.inj h
    have hi := profiles_parity base k odd os rs hr
    obtain ⟨hk, hExp, hBag⟩ := (show o.1 = r.1 ∧ o.2.exponent = r.2.exponent ∧
      indexBag o.2.indices = indexBag r.2.indices by simpa [profileKey] using he)
    have hw : weight base o.2 = weight base r.2 := by
      unfold weight
      rw [hExp]
      exact congrArg _ (((indexBag_perm hBag).map _).prod_eq)
    simp only [paritySum, List.map_cons, List.sum_cons, evenWeight, oddWeight] at hi ⊢
    rw [hi, hk, hExp, hw]

/-- Multiply the nonzero signature bins without an intermediate list. -/
noncomputable def groupProduct (base : Bool → ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ ih data =>
      let ix := Nat.land data 127
      let b := bif Nat.ble 80 ix then base true (Nat.sub ix 80) else base false ix
      Nat.mul (Nat.pow b (Nat.land (Nat.shiftRight data 7) 127)) (ih (Nat.shiftRight data 14))) n

private theorem groupProduct_eq (base : Bool → ℕ → ℕ) (n data : ℕ) :
    groupProduct base n data = ((unpackGroups n data).map fun g => base g.1.1 g.1.2 ^ g.2).prod := by
  induction n generalizing data with
  | zero => rfl
  | succ n ih =>
    simp only [groupProduct, unpackGroups, List.map_cons, List.prod_cons]
    change (bif Nat.ble 80 (Nat.land data 127) then _ else _) ^ _ * groupProduct base n _ = _
    rw [ih]
    by_cases h : 80 ≤ Nat.land data 127
    · rw [show Nat.ble 80 (Nat.land data 127) = true by simpa using h, Bool.cond_true, ite_eq_left h]
      rfl
    · rw [show Nat.ble 80 (Nat.land data 127) = false by simpa [← Bool.not_eq_true] using h,
          Bool.cond_false, ite_eq_right h]

noncomputable def HistogramRow.numerator (base : Bool → ℕ → ℕ) (row : HistogramRow) : ℕ :=
  2^(row.exponent / 2) * groupProduct base (Nat.land row.packed 63) (Nat.shiftRight row.packed 6)

private theorem group_product (base : Bool → ℕ → ℕ) (gs : List (FactorIndex × ℕ)) :
    ((gs.flatMap (fun g => List.replicate g.2 g.1)).map (fun i => base i.1 i.2)).prod =
    (gs.map fun g => base g.1.1 g.1.2 ^ g.2).prod := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate, ih, List.map_cons, List.prod_cons]

private theorem expanded_weight (base : Bool → ℕ → ℕ) (row : HistogramRow) :
    weight base row.expand.2 = row.numerator base := by
  simp only [HistogramRow.expand, weight, HistogramRow.numerator, group_product, groupProduct_eq, HistogramRow.groups]

noncomputable def HistogramRow.contribution (row : HistogramRow) (base : Bool → ℕ → ℕ) (k : ℕ) (odd : Bool) : ℕ :=
  if row.size = k ∧ decide (row.exponent % 2 = 1) = odd then row.numerator base else 0

private theorem expanded_parity (rows : List HistogramRow) (base : Bool → ℕ → ℕ) (k : ℕ) (odd : Bool) :
    paritySum (rows.map HistogramRow.expand) base k odd =
    (rows.map fun r => r.contribution base k odd).sum := by
  unfold paritySum
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  dsimp only [Function.comp_apply]
  simp only [evenWeight, oddWeight, expanded_weight]
  change (if r.size = k then (if odd then (if _ then _ else _) else (if _ then _ else _)) else 0) = _
  cases odd <;> by_cases hs : r.size = k <;> by_cases he : r.exponent % 2 = 1 <;>
    simp [HistogramRow.contribution, hs, he, HistogramRow.expand]

noncomputable def projectedWeights (a : Basis) (rows : List HistogramRow) : List ℕ :=
  let sum (k : ℕ) (odd : Bool) := (rows.map fun r => r.contribution a.base k odd).sum
  [sum 2 false, sum 2 true, sum 3 false, sum 3 true, sum 4 false, sum 4 true]

theorem replayWeights_projected {G : Consts} {tokens : List ℕ} {rows : List HistogramRow}
    (h : (replayProfiles G tokens).map profileKey = (rows.map HistogramRow.expand).map profileKey)
    (a : Basis) : replayWeights G a tokens = projectedWeights a rows := by
  have hb (k : ℕ) (odd : Bool) :=
    (profiles_parity a.base k odd _ _ h).trans (expanded_parity rows a.base k odd)
  simp only [replayWeights, projectedWeights, hb]

end Sarkozy.Supplement.PartitionData
