module

public import Supplement.SelectedUpperRowReserved
public import Supplement.SelectedUpperRowSound

/-! The ordinary and reserved upper rows use the selected extraction at each
prime. All six real band gates are derived from the numerical certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs

/-- The selected matching covariance occurs in two places in §25. One bound
at the smaller of the two printed coefficients supplies both uses. -/
structure PrimeForms (ordinary : Bool) (field : FieldTy) {X : Type} [Fintype X] [DecidableEq X] (E F : FiniteLaw (Fin 3 → X))
    (r : ℝ) (v : Row) (h : ℚ) : Prop where
  mid : field ≠ .E → (ordinary = true ∨ field = .L) → ∀ ξ, (nuOf E).weight ξ ≠ 0 →
    Real.exp (-(v.ell:ℝ)) ≤ midDens E F ξ ∧ midDens E F ξ ≤ Real.exp v.ell
  marL : (ordinary = true ∨ field = .L) → ∀ ξ, (nuOf E).weight ξ ≠ 0 → nrm (nubOf E ξ)
    (fun x => kone (nubOf E ξ) (foldUnit E F ξ) x - 1) ≤ (v.marginal:ℝ)*r
  fold : ∀ ξ, (nuOf E).weight ξ ≠ 0 →
    FormBound (nubOf E ξ) (foldCov (nubOf E ξ) (foldUnit E F ξ)) ((v.cF:ℝ)*r)
  matching : field ≠ .E → ∀ ξ, (nuOf E).weight ξ ≠ 0 →
    FormBound (nubOf E ξ) (matchCov (kernelOf E E ξ)) (min (v.cE:ℝ) (h:ℝ)*r)
  joint : field ≠ .E → ∀ ξ, (nuOf E).weight ξ ≠ 0 → JointBlockLower (nubOf E ξ) (matchCov (kernelOf E E ξ))
    (foldCov (nubOf E ξ) (foldUnit E F ξ)) ((v.joint:ℝ)*r)

/-- A lower bound for a two-by-two block from its two separate form bounds. -/
theorem joint_of_separate {X : Type} [Fintype X] {μ : FiniteLaw X} {A B : X → X → ℝ}
    {a b : ℝ} (hb : 0 ≤ b) (hm : FormBound μ A a) (hf : FormBound μ B b) :
    JointBlockLower μ A B (a+b) := by
  intro x y
  have hxx := (abs_le.mp (hm x x)).1
  have hyy := (abs_le.mp (hm y y)).1
  have hxy := (abs_le.mp (hf x y)).1
  nlinarith [mul_nonneg hb (sq_nonneg (nrm μ x-nrm μ y))]

theorem PrimeForms.toCert {X : Type} [Fintype X] [DecidableEq X] {E F : FiniteLaw (Fin 3 → X)}
    {ordinary : Bool} {field : FieldTy} {r : ℝ} {v : Row} {h : ℚ} (hr : 0 ≤ r)
    (hprice : field = .E → 0 ≤ v.cF ∧ v.cE+v.cF ≤ v.joint)
    (H : PrimeForms ordinary field E F r v h)
    (hleft : ∀ ξ, (nuOf E).weight ξ ≠ 0 → nrm (nubOf E ξ)
      (fun x => kone (nubOf E ξ) (foldUnit E F ξ) x - 1) ≤ (v.marginal:ℝ)*r)
    (hmar : ∀ ξ, (nuOf E).weight ξ ≠ 0 → nrm (nubOf E ξ)
      (fun x => kone' (nubOf E ξ) (foldUnit E F ξ) x - 1) ≤ (v.marginal:ℝ)*r)
    (hmid : ∀ ξ, (nuOf E).weight ξ ≠ 0 → Real.exp (-(v.ell:ℝ)) ≤ midDens E F ξ ∧ midDens E F ξ ≤ Real.exp v.ell)
    (hmatch : field = .E → ∀ ξ, (nuOf E).weight ξ ≠ 0 →
      FormBound (nubOf E ξ) (matchCov (kernelOf E E ξ)) (min (v.cE:ℝ) (h:ℝ)*r)) :
    JointPrimeCert E F r v.ell v.marginal v.cF v.cE v.joint h := by
  have matching : ∀ ξ, (nuOf E).weight ξ ≠ 0 →
      FormBound (nubOf E ξ) (matchCov (kernelOf E E ξ)) (min (v.cE:ℝ) (h:ℝ)*r) :=
    if he : field = .E then hmatch he else H.matching he
  exact {
    mid := hmid
    marL := hleft
    marR := hmar
    foldC := H.fold
    matchC ξ hξ := Blocks.FormBound.mono (matching ξ hξ) (mul_le_mul_of_nonneg_right (min_le_left ..) hr)
    joint := by
      intro ξ hξ
      by_cases he : field = .E
      · obtain ⟨hc,hs⟩ := hprice he
        have hc' : 0 ≤ (v.cF:ℝ) := by exact_mod_cast hc
        have hs' : (v.cE:ℝ)+(v.cF:ℝ) ≤ (v.joint:ℝ) := by exact_mod_cast hs
        apply Blocks.JointBlockLower.mono (joint_of_separate (mul_nonneg hc' hr) (matching ξ hξ) (H.fold ξ hξ))
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right ((add_le_add (min_le_left _ _) le_rfl).trans hs') hr
      · exact H.joint he ξ hξ
    rowE ξ hξ := Blocks.FormBound.mono (matching ξ hξ) (mul_le_mul_of_nonneg_right (min_le_right ..) hr)
  }

/-- Both layer conventions, at the actual prime row laws. -/
def PhysicalRows (k : Fin 310) : Prop :=
  ∀ (f : FieldTy) (p : ℕ) [Fact p.Prime], p%4=3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
    WeilBound (ZMod p) → (2:ℝ)^20 ≤ p → ∀ hne : TailNonempty p,
    let W := tailFieldLaws p hne
    let v := (entry k).prices
    PrimeForms true f (rowLaw2 W .E rfl f) (rowLaw2 W .F rfl f) (√(p:ℝ))⁻¹ (v true (toFType f)) (bandOrd k f).h ∧
    PrimeForms false f (rowLaw1 W .E rfl f) (rowLaw1 W .F rfl f) (√(p:ℝ))⁻¹ (v false (toFType f)) (bandRes k f).h

theorem upperRowCert_of_physical (k : Fin 310) (h : PhysicalRows k) : UpperRowCert k := by
  intro f
  obtain ⟨hs,hrows⟩ := checks k
  let a := CompletionData.record k
  let v := (entry k).prices
  obtain ⟨ho,hr⟩ := hrows (toFType f)
  constructor
  · let u := v true (toFType f)
    refine ⟨u.ell,u.marginal,u.cF,u.cE,u.joint,a.ordT (toFType f),Row.sound hs ho,?_⟩
    intro p _ h3 hlo hhi hw h20 hne
    let H := (h f p h3 hlo hhi hw h20 hne).1
    have left := H.marL (Or.inl rfl)
    apply H.toCert (by positivity) (by rintro rfl; exact matchingFieldPrices k true) left
      (RowReversal.two_right f p hw h20 hne _ left)
    · by_cases he : f = .E
      · subst f; exact two_middle k p hlo hw h20 hne
      · exact H.mid he (Or.inl rfl)
    · rintro rfl
      simpa [samplingPrice,u,v,toFType] using two_matching k p hlo hne
  · let u := v false (toFType f)
    refine ⟨u.ell,u.marginal,u.cF,u.cE,u.joint,a.resT (toFType f),Row.sound hs hr,?_⟩
    intro p _ h3 hlo hhi hw h20 hne
    let H := (h f p h3 hlo hhi hw h20 hne).2
    let E := rowLaw1 (tailFieldLaws p hne) .E rfl f
    let F := rowLaw1 (tailFieldLaws p hne) .F rfl f
    have left : ∀ ξ, (nuOf E).weight ξ ≠ 0 → nrm (nubOf E ξ)
        (fun x => kone (nubOf E ξ) (foldUnit E F ξ) x-1) ≤ (u.marginal:ℝ)*(√(p:ℝ))⁻¹ := by
      cases f with
      | L => exact H.marL (Or.inr rfl)
      | F => exact RowCounts.Reserved.reserved_marginal true k p hlo hw h20 hne
      | E => exact RowCounts.Reserved.reserved_marginal false k p hlo hw h20 hne
    apply H.toCert (by positivity) (by rintro rfl; exact matchingFieldPrices k false) left
      (RowReversal.one_right f p hw h20 hne _ left)
    · cases f with
      | L => exact H.mid (by decide) (Or.inr rfl)
      | F => exact RowCounts.Reserved.reserved_fold_middle k p hlo hw h20 hne
      | E => exact one_middle k p hlo hw h20 hne
    · rintro rfl
      simpa [samplingPrice,u,v,toFType] using one_matching k p hlo hne

end Sarkozy.RecordInduction.UpperPrime.JointRows
