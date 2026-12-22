module

public import Sarkozy.UpperCapsPaper.StarPivotOrders
public import Sarkozy.UpperCapsPaper.StarPivotBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # The geometric support groups as sums over the powerset of the earlier vertices -/

@[expose] public section

namespace Sarkozy.UpperCapsPaper.StarPivot

open scoped BigOperators

/-- The six integer moments contributed by one signed coefficient c. -/
def supportTerms (s : Nat) (c : Int) : Group :=
  if s < 2 then Group.zero else
    let b := c.natAbs
    let h := 2 * (s / 2)
    ⟨b*b, b, b*h, b*(s-1)*h, b*s, b*s*s⟩

private theorem contribution_eq (s : Nat) (z : Signs) :
    contribution s z = supportTerms s ((pop z.pos : Int) - pop z.neg) := by
  have h (a b : Nat) : ((a : Int) - b).natAbs = (a-b)+(b-a) := by omega
  simp [contribution, supportTerms, h]

variable {U : Type*} [DecidableEq U]

/-- Coefficient of a support T of previous vertices adjoining an initial product of columns z. -/
def supportCoeff (mask : U → Signs) (z : Signs) (T : Finset U) : Int :=
  ((List.range 36).map fun j => columnSign z j * ∏ i ∈ T, columnSign (mask i) j).sum

private theorem supportCoeff_insert (mask : U → Signs) (z : Signs) {a : U} {T : Finset U}
    (ha : a ∉ T) : supportCoeff mask z (insert a T) = supportCoeff mask (extend (mask a) z) T := by
  simp [supportCoeff, Finset.prod_insert ha, extend_columnSign, Int.mul_left_comm, Int.mul_assoc]

/-- Every moment computed by the mask recursion is the sum over all distinct subsets
of the earlier physical vertices. This also covers repeated or identical signed rows. -/
theorem subsetGroups_powerset (mask : U → Signs) (xs : List U) (hx : xs.Nodup)
    (z : Signs) (s : Nat) (f : Group → ℝ) (hf : ∀ g h, f (g.add h) = f g + f h) :
    f (subsetGroups (xs.map mask) z s) =
      ∑ T ∈ xs.toFinset.powerset, f (supportTerms (s+T.card) (supportCoeff mask z T)) := by
  induction xs generalizing z s with
  | nil => simp [subsetGroups, supportCoeff, contribution_eq, signedCoefficient]
  | cons a xs ih =>
    have h := List.nodup_cons.mp hx
    have ha : a ∉ xs.toFinset := by simpa using h.1
    simp only [List.map_cons, subsetGroups_cons, hf, ih h.2, List.toFinset_cons,
      Finset.sum_powerset_insert ha]
    congr 1
    apply Finset.sum_congr rfl
    intro T hT
    have haT : a ∉ T := fun haT => ha (Finset.mem_powerset.mp hT haT)
    rw [Finset.card_insert_of_notMem haT, supportCoeff_insert mask z haT]
    simp [Nat.add_left_comm, Nat.add_comm]

open Finset SecondOrder

/-- Removing the greatest vertex identifies its analytic pivot group with the
subsets of size at least two made from earlier vertices. -/
theorem sum_pivot_erase {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V] (i : V) (f : Finset V → ℝ) :
    ∑ T : pivotGroup supports3 i, f T.val =
      ∑ T ∈ (univ.filter (· < i)).powerset, if 2 ≤ T.card then f (insert i T) else 0 := by
  let P : Finset (Finset V) := (univ.filter (· < i)).powerset
  have hlt {T : Finset V} (h : T ∈ P) {v : V} (hv : v ∈ T) : v < i :=
    (mem_filter.mp (mem_powerset.mp h hv)).2
  have hnot {T : Finset V} (h : T ∈ P) : i ∉ T := fun hi => (lt_irrefl i) (hlt h hi)
  have hmem {T : Finset V} (h : T ∈ pivotGroup supports3 i) : T.erase i ∈ P := by
    apply mem_powerset.mpr
    intro v hv
    obtain ⟨hn, hT⟩ := mem_erase.mp hv
    exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (le_pivot h hT) hn⟩
  have hpiv {T : Finset V} (h : T ∈ P) (hc : 2 ≤ T.card) :
      insert i T ∈ pivotGroup supports3 i := by
    apply mem_pivotGroup.mpr
    have hi := hnot h
    constructor
    · simp [supports3, hi, hc]
    · have hne : (insert i T).Nonempty := insert_nonempty _ _
      rw [← coe_max' hne]
      apply congrArg (fun x : V => (x : WithBot V))
      exact (max'_eq_iff _ hne _).2 ⟨mem_insert_self _ _, fun v hv => by
        rcases mem_insert.mp hv with rfl | hT
        · rfl
        · exact (hlt h hT).le⟩
  rw [sum_coe_sort]
  change _ = ∑ T ∈ P, _
  rw [← sum_filter]
  refine sum_bij' (fun T _ => T.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro T h
    apply mem_filter.mpr
    have h3 := supports3_card (mem_pivotGroup.mp h).1
    exact ⟨hmem h, by rw [card_erase_of_mem (pivot_mem h)]; omega⟩
  · intro T h
    exact hpiv (mem_filter.mp h).1 (mem_filter.mp h).2
  · intro T h
    exact insert_erase (pivot_mem h)
  · intro T h
    exact erase_insert (hnot (mem_filter.mp h).1)
  · intro T h
    rw [insert_erase (pivot_mem h)]

/-- Identifies a scalar component of the physical pivot moment with the corresponding
field of the integer group reconstructed from the preceding vertices. -/
private theorem pivotMoment {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V] (i : V)
    (xs : List V) (hx : xs.Nodup) (hxs : xs.toFinset = Finset.univ.filter (· < i))
    (mask : V → Signs) (c : Finset V → ℝ)
    (hc : ∀ T : Finset V, i ∉ T → (supportCoeff mask (mask i) T : ℝ) = c (insert i T))
    (f : Group → ℝ) (eval : Nat → ℝ → ℝ)
    (hf : ∀ g h, f (g.add h) = f g + f h) (h0 : f Group.zero = 0)
    (he : ∀ t : Nat, ∀ b : Int, 2 ≤ t → f (supportTerms t b) = eval t b) :
    (∑ T : pivotGroup supports3 i, eval (T.val.card-1) (c T.val)) =
      f (subsetGroups (xs.map mask) (mask i) 0) := by
  rw [sum_pivot_erase i (fun T => eval (T.card-1) (c T)),
    subsetGroups_powerset mask xs hx _ _ f hf, hxs]
  apply Finset.sum_congr rfl
  intro T hT
  have hi : i ∉ T := fun h => (lt_irrefl i) (mem_filter.mp (mem_powerset.mp hT h)).2
  simp only [Nat.zero_add]
  by_cases hcard : 2 ≤ T.card
  · simp [hcard, he T.card _ hcard, hc T hi, card_insert_of_notMem hi]
  · simp [hcard, supportTerms, Nat.lt_of_not_ge hcard, h0]

/-- All six computed fields equal the analytic pivot sums on supports of size at least three. -/
theorem pivot_group_agrees {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V] (i : V)
    (xs : List V) (hx : xs.Nodup) (hxs : xs.toFinset = Finset.univ.filter (· < i))
    (mask : V → Signs) (c : Finset V → ℝ)
    (hc : ∀ T : Finset V, i ∉ T → (supportCoeff mask (mask i) T : ℝ) = c (insert i T)) :
    (subsetGroups (xs.map mask) (mask i) 0).agreesWith
      (fun T : pivotGroup supports3 i => c T.val) (fun T => T.val.card - 1) := by
  let sm := pivotMoment i xs hx hxs mask c hc
  refine ⟨sm (fun g => g.a) (fun _ a => a^2) ?_ (by norm_num [Group.zero]) ?_,
    sm (fun g => g.l) (fun _ a => |a|) ?_ (by norm_num [Group.zero]) ?_,
    sm (fun g => g.u) (fun s a => |a| * Target.gam s) ?_ (by norm_num [Group.zero]) ?_,
    sm (fun g => g.v) (fun s a => |a| * ((s:ℝ)-1) * Target.gam s) ?_ (by norm_num [Group.zero]) ?_,
    sm (fun g => g.w) (fun s a => |a| *s) ?_ (by norm_num [Group.zero]) ?_,
    sm (fun g => g.x) (fun s a => |a| *(s:ℝ)^2) ?_ (by norm_num [Group.zero]) ?_⟩
  all_goals first | (intro g h; simp [Group.add]) | skip
  all_goals
    intro t b ht
    have ht' : 1 ≤ t := by omega
    simp [supportTerms, Nat.not_lt.mpr ht, Nat.cast_natAbs, Nat.cast_sub ht', Target.gam,
      pow_two, mul_assoc]

open Sarkozy.SpectralD.Root

/-- Sum over the numbered table columns agrees with sum over the physical half. -/
private theorem sum_columns {V : Type*} [Fintype V] (code : V → Nat) (f : Nat → Int)
    (hc : Finset.univ.image code = Finset.range 36) (hi : Function.Injective code) :
    ((List.range 36).map f).sum = ∑ v, f (code v) := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, ← hc,
    Finset.sum_image (fun _ _ _ _ h => hi h)]

private theorem coeff_physical {p : Nat} [Fact p.Prime] (D : Cuts.SpecData Slot)
    (hp : p % 4 = 3) (code : D.cut.Half → Nat) (mask : D.cut.Half → Signs)
    (hc : Finset.univ.image code = Finset.range 36) (hi : Function.Injective code)
    (hm : ∀ v k, columnSign (mask v) (code k) = D.sgn v k)
    (v : D.cut.Half) (T : Finset D.cut.Half) (hv : v ∉ T) :
    (supportCoeff mask (mask v) T : ℝ) =
      SecondOrder.starCoeff D.Nset (Spectral.starCoef (p := p) D) (insert v T) := by
  rw [starCoeff_three D hp, supportCoeff, sum_columns code _ hc hi]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  simp [hm, Finset.prod_insert hv]

def LL20_mask (v : LL20.cut.Half) : Signs := rowSigns (LL20_sigTable.getD (slotCode v.1) [])
def LL22_mask (v : LL22.cut.Half) : Signs := rowSigns (LL22_sigTable.getD (slotCode v.1 / 2) [])

theorem LL20_supportCoeff {p : Nat} [Fact p.Prime] (hp : p % 4 = 3)
    (v : LL20.cut.Half) (T : Finset LL20.cut.Half) (hv : v ∉ T) :
    (supportCoeff LL20_mask (LL20_mask v) T : ℝ) =
      SecondOrder.starCoeff LL20.Nset (Spectral.starCoef (p := p) LL20) (insert v T) :=
  coeff_physical LL20 hp (fun k => slotCode k.1) _ (by decide +kernel)
    (slotCode_injective.comp Subtype.val_injective) LL20_columnSign v T hv

theorem LL22_supportCoeff {p : Nat} [Fact p.Prime] (hp : p % 4 = 3)
    (v : LL22.cut.Half) (T : Finset LL22.cut.Half) (hv : v ∉ T) :
    (supportCoeff LL22_mask (LL22_mask v) T : ℝ) =
      SecondOrder.starCoeff LL22.Nset (Spectral.starCoef (p := p) LL22) (insert v T) :=
  coeff_physical LL22 hp (fun k => slotCode k.1 / 2) _ (by decide +kernel)
    LL22_code_injective LL22_columnSign v T hv

end Sarkozy.UpperCapsPaper.StarPivot
