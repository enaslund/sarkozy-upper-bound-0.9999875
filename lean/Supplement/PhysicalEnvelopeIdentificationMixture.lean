module

public import Supplement.PhysicalEnvelopeIdentificationPrices

/-! Normalization, support and affine invariance for the twelve-query tail mixture.
The replacement law is supplied only on the 94 indices selected for repair. -/

@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperComparison Sarkozy.TailPrices
  Sarkozy.PartVRecords Sarkozy.Mixing

noncomputable def retained (r : ℝ) (i : UpIdx) :=
  if paperFate i = .deleted then 0 else upCoeff tailWeights r i

theorem retained_sum (r : ℝ) : ∑ i, retained r i = upPoly tailWeights r - piDel r := by
  have he (i : UpIdx) : retained r i + (if paperFate i = .deleted then upCoeff tailWeights r i else 0)
      = upCoeff tailWeights r i := by unfold retained; split_ifs <;> simp
  have h := congrArg (fun w : UpIdx → ℝ => ∑ i, w i) (funext he)
  simp only [sum_add_distrib,← sum_filter,deletion_polynomial,sum_upCoeff] at h
  linarith

theorem retained_nonneg {r : ℝ} (hr : 0 ≤ r) (i : UpIdx) : 0 ≤ retained r i := by
  unfold retained
  split_ifs <;> first | exact le_rfl | exact upCoeff_nonneg _ hr i

theorem retained_pos {r : ℝ} (hr : 0 ≤ r) : 0 < ∑ i, retained r i := by
  refine sum_pos' (fun i _ => retained_nonneg hr i) ⟨UpperComparison.rootIdx,mem_univ _,?_⟩
  have hk : paperFate UpperComparison.rootIdx = .kept := by decide +kernel
  simp only [retained,hk,reduceCtorEq,↓reduceIte]
  simp [upCoeff,UpperComparison.rootIdx,PType.deg,tailWeights.w_LL]

noncomputable def recordWeights {r : ℝ} (hr : 0 ≤ r) : FiniteLaw UpIdx where
  weight i := retained r i / (∑ j, retained r j)
  nonneg i := div_nonneg (retained_nonneg hr i) (retained_pos hr).le
  total := by rw [← sum_div,div_self (retained_pos hr).ne']

variable {p : ℕ} [Fact p.Prime] (hne : TailNonempty p)

abbrev Replacements := (i : UpIdx) → paperFate i = .changed → FiniteLaw (Slot → ZMod p)

noncomputable def selectedComponent (R : Replacements (p := p)) (i : UpIdx) : FiniteLaw (Slot → ZMod p) :=
  if h : paperFate i = .changed then R i h else upComponent (tailFieldLaws p hne) i

/-- Kept records keep their physical laws. Deleted records have weight zero. -/
noncomputable def twelveLaw (R : Replacements (p := p)) : FiniteLaw (Slot → ZMod p) :=
  FiniteLaw.mixture (recordWeights (tailR_nonneg p)) (selectedComponent hne R)

def OnTwelve (L : FiniteLaw (Slot → ZMod p)) : Prop :=
  ∀ z, L.weight z ≠ 0 → ∀ b v, quadraticChar (ZMod p) (z (paperTarget b v) - z (paperSource b v)) = 1

theorem twelveLaw_support (R : Replacements (p := p)) (hR : ∀ i h, OnTwelve (R i h)) :
    OnTwelve (twelveLaw hne R) := by
  intro z hz
  change ∑ i, (recordWeights _).weight i * (selectedComponent hne R i).weight z ≠ 0 at hz
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨hw,hz'⟩ := mul_ne_zero_iff.mp hi
  cases h : paperFate i with
  | kept =>
    have ha : acceptsTwelve i := by
      by_contra hn
      simp only [paperFate,ite_eq_right hn] at h
      split at h <;> contradiction
    exact accepts_support hne i ha z (by simpa [selectedComponent,h] using hz')
  | changed => exact hR i h z (by simpa only [selectedComponent,dite_eq_left h] using hz')
  | deleted => exact False.elim (hw (by simp [recordWeights,retained,h]))

theorem twelveLaw_invariant (R : Replacements (p := p))
    (hR : ∀ i h, AffineInvariant p (R i h).weight) : AffineInvariant p (twelveLaw hne R).weight := by
  intro α β hα z
  change ∑ i, _ * (selectedComponent hne R i).weight _ = ∑ i, _ * (selectedComponent hne R i).weight _
  apply sum_congr rfl
  intro i _
  by_cases h : paperFate i = .changed
  · simp only [selectedComponent,dite_eq_left h,hR i h α β hα z]
  · simp only [selectedComponent,dite_eq_right h,tail_component_invariant p hne i α β hα z]

theorem twelveLaw_uniform (R : Replacements (p := p))
    (hR : ∀ i h, AffineInvariant p (R i h).weight) : HasUniformMarginals (twelveLaw hne R) :=
  uniform_of_translation _ fun β z => by
    simpa only [one_mul] using twelveLaw_invariant hne R hR 1 β (map_one _) z

/-- Under the normalized law each of the twelve observed pairs has the uniform
strict-square-pair law of the manuscript. -/
theorem twelveLaw_pair (hp2 : p ≠ 2) (R : Replacements (p := p)) (hR : ∀ i h, OnTwelve (R i h))
    (hInv : ∀ i h, AffineInvariant p (R i h).weight)
    (b : Bool) (v : ZMod 6) (x y : ZMod p) :
    srcWeight (TraceMixing.pairJoint (twelveLaw hne R) (paperSource b v) (paperTarget b v)) (x,y) =
      omegaWeight p x y := by
  apply pair_of_invariant hp2 _ (twelveLaw_invariant hne R hInv)
  · intro he
    have he' := congrArg (fun s : Slot => s.2.2) he
    exact (by decide : (0 : Fin 2) ≠ 1) he'
  · exact fun z hz => twelveLaw_support hne R hR z hz b v

end Sarkozy.RecordInduction.TailIdentification
