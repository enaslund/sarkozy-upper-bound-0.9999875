module

public import Supplement.PhysicalPriceTotals
public import Supplement.PhysicalUpperRecordsObserved
public import Sarkozy.MainFinal.UpperPrices
public import Sarkozy.EnvelopesPaper.Summability

/-! # Changed two-layer laws and the direct upper comparison

For a changed physical record we work with its law before emission. The two
centred form estimates use the original half marginal. They give the brackets
of the emitted change and hence a comparison atom with its full denominator.
-/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.UpperRepair

open Sarkozy.PartV Sarkozy.RecordExpansion Sarkozy.UpperComparison Sarkozy.ComparisonLawPaper
  Sarkozy.Labellings Sarkozy.Recentering Sarkozy.TheoremC Sarkozy.Structured

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i, Fact (pr i).Prime]
  (hne : UpperNonempty pr) (r : ℝ)

abbrev pattern (t : PType × PType) := t.1.Pat × t.2.Pat
abbrev ordinary (t : PType × PType) (φ : pattern t) : UpIdx := (true, ⟨t, φ⟩)

/-- Support and geometric symmetries of a changing two-layer record. -/
structure LayerLaw (t : PType × PType) (φ : pattern t) where
  law : FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → BlockLabel pr)
  support : LayersSupported law (recHalf pr hne t)
  supported_queries : ∀ y, law.weight y ≠ 0 → ∀ (j : Chamber) (i : ι),
    quadraticChar (ZMod (pr i)) (y (upEmission (t.1.pat φ.1) (t.2.pat φ.2) (queryTarget j)) i -
      y (upEmission (t.1.pat φ.1) (t.2.pat φ.2) (querySource j)) i) = 1
  translate : ∀ (c : BlockLabel pr) y, law.weight (fun w => y w + c) = law.weight y

/-- The bounds on a changed record concern exactly the field tests obtained from
an emitted half. This includes the restricted LC/CL and LR/RL estimates of §26a. -/
structure Layer (t : PType × PType) (φ : pattern t) (cs ca : ℝ) extends LayerLaw pr hne t φ where
  sym : ∀ F G, |(observedForm pr hne φ law F G + observedForm pr hne φ law G F) / 2| ≤
    cs * r * observedNorm pr hne φ F * observedNorm pr hne φ G
  skew : ∀ F G, |(observedForm pr hne φ law F G - observedForm pr hne φ law G F) / 2| ≤
    ca * r * observedNorm pr hne φ F * observedNorm pr hne φ G

/-- A full field-space estimate specializes to the observed tests for any emission. -/
def Layer.ofFullBounds {hne : UpperNonempty pr} {r : ℝ} {t : PType × PType} {φ : pattern t} {cs ca : ℝ} (D : LayerLaw pr hne t φ)
    (hS : ∀ f g, |(recChangeForm pr hne t D.law f g + recChangeForm pr hne t D.law g f) / 2| ≤
      cs * r * mnrm (recHalf pr hne t) (recU pr hne t) f * mnrm (recHalf pr hne t) (recU pr hne t) g)
    (hA : ∀ f g, |(recChangeForm pr hne t D.law f g - recChangeForm pr hne t D.law g f) / 2| ≤
      ca * r * mnrm (recHalf pr hne t) (recU pr hne t) f * mnrm (recHalf pr hne t) (recU pr hne t) g) :
    Layer pr hne r t φ cs ca where
  toLayerLaw := D
  sym F G := hS (pullTest pr φ F) (pullTest pr φ G)
  skew F G := hA (pullTest pr φ F) (pullTest pr φ G)

/-- Translation invariance under the full product of residue groups gives
uniform single-label marginals for a block law, including a mixture of repairs. -/
private theorem vertex_uniform {W F : Type*} [Fintype W] [DecidableEq W] [AddCommGroup F] [Fintype F]
    (lam : FiniteLaw (W → F)) (htr : ∀ (c : F) z, lam.weight (fun w => z w + c) = lam.weight z)
    (w : W) (f : F → ℝ) : lam.expect (fun z => f (z w)) = (FiniteLaw.uniform F).expect f := by
  have hshift : ∀ c : F, lam.expect (fun z => f (z w + c)) = lam.expect (fun z => f (z w)) := by
    intro c
    let T : (W → F) ≃ (W → F) := Equiv.piCongrRight fun _ => Equiv.addRight c
    unfold FiniteLaw.expect
    calc ∑ z, lam.weight z * f (z w + c) = ∑ z, lam.weight (T z) * f (T z w) :=
          sum_congr rfl fun z _ => by rw [show lam.weight (T z) = lam.weight z from htr c z]; rfl
      _ = ∑ z, lam.weight z * f (z w) := Fintype.sum_equiv T _ (fun z => lam.weight z * f (z w))
          fun _ => rfl
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ c : F, lam.expect (fun z => f (z w + c)) =
      lam.expect (fun _ => ∑ y : F, f y) := by
    unfold FiniteLaw.expect
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft (z w)) _ _ fun _ => rfl
  rw [sum_congr rfl fun c _ => hshift c, sum_const, card_univ, nsmul_eq_mul,
    FiniteLaw.expect_const] at hsum
  rw [FiniteLaw.expect_uniform]
  field_simp
  linarith [hsum]

theorem Layer.accepts {hne r t φ cs ca} (D : Layer pr hne r t φ cs ca)
    (z : Slot → BlockLabel pr) (hz : (emit D.law (upEmission (t.1.pat φ.1) (t.2.pat φ.2))).weight z ≠ 0) :
    ∀ (j : Chamber) (i : ι), quadraticChar (ZMod (pr i)) (z (queryTarget j) i - z (querySource j) i) = 1 := by
  obtain ⟨y, hy, rfl⟩ := emit_support _ _ hz
  exact D.supported_queries y hy

theorem Layer.uniform {hne r t φ cs ca} (D : Layer pr hne r t φ cs ca) :
    HasUniformMarginals (emit D.law (upEmission (t.1.pat φ.1) (t.2.pat φ.2))) :=
  emit_uniform _ _ (vertex_uniform D.law D.translate)

structure Records where
  cs : UpIdx → ℝ
  ca : UpIdx → ℝ
  cs_nonneg : ∀ ρ, 0 ≤ cs ρ
  ca_nonneg : ∀ ρ, 0 ≤ ca ρ
  layer : ∀ t φ, upperFate (ordinary t φ) = .changed →
    Layer pr hne r t φ (cs (ordinary t φ)) (ca (ordinary t φ))

variable {pr hne r} (R : Records pr hne r)

noncomputable def Records.newLaw : UpIdx → FiniteLaw (Slot → BlockLabel pr)
  | (true, ⟨t, φ⟩) =>
    if h : upperFate (ordinary t φ) = .changed
    then emit (R.layer t φ h).law (upEmission (t.1.pat φ.1) (t.2.pat φ.2))
    else upComponent (upperBlockFieldLaws pr hne) (ordinary t φ)
  | (false, ρ) => upComponent (upperBlockFieldLaws pr hne) (false, ρ)

private theorem folded_unchanged (i : (Σ t : PType × PType, pattern t)) :
    upperFate (false, i) ≠ .changed := by
  rcases i with ⟨t,φ⟩
  change (if FoldedEdgeAccepts t φ then Fate.kept else Fate.deleted) ≠ .changed
  split <;> decide

noncomputable def Records.coef (e : ChangeType) : UpIdx → ℝ :=
  match e with | .sym => R.cs | .skew => R.ca

private theorem form_bracket (hr : 0 ≤ r) (ρ : UpIdx) (hc : upperFate ρ = .changed)
    (e : ChangeType) :
    reservedCut.Bracket ((R.coef e ρ * r) • upperEnv pr hne ρ)
      (changePart e (signedIntegral (R.newLaw ρ).weight -
        signedIntegral (upComponent (upperBlockFieldLaws pr hne) ρ).weight))
      ((R.coef e ρ * r) • upperEnv pr hne ρ) := by
  rcases ρ with ⟨b,t,φ⟩
  cases b
  · exact False.elim (folded_unchanged _ hc)
  · let D := R.layer t φ hc
    have hm := plusMarginal_nonneg reservedCut (upComponent (upperBlockFieldLaws pr hne) (ordinary t φ)).nonneg
    simp only [Records.newLaw, dite_eq_left hc]
    cases e with
    | sym =>
      apply bracket_of_norm_bound reservedCut hm (mul_nonneg (R.cs_nonneg _) hr)
      intro F G
      rw [changePart, form_symPart, emitted_form pr hne φ D.law D.support,
        emitted_form pr hne φ D.law D.support, emitted_norm pr hne φ F, emitted_norm pr hne φ G]
      exact D.sym F G
    | skew =>
      apply bracket_of_norm_bound reservedCut hm (mul_nonneg (R.ca_nonneg _) hr)
      intro F G
      rw [changePart, form_skewPart, emitted_form pr hne φ D.law D.support,
        emitted_form pr hne φ D.law D.support, emitted_norm pr hne φ F, emitted_norm pr hne φ G]
      exact D.skew F G

/-- The selected upper atom assembled from its changing two-layer laws. -/
noncomputable def Records.inputs (W : UpperWeights) (hr : 0 ≤ r) : UpperAtomInputs pr hne W r where
  new := R.newLaw
  new_accepts := by
    rintro ⟨b,t,φ⟩ hc
    cases b
    · exact False.elim (folded_unchanged _ hc)
    · simpa only [Records.newLaw, dite_eq_left hc] using (R.layer t φ hc).accepts
  new_uniform := by
    rintro ⟨b,t,φ⟩ hc
    cases b
    · exact False.elim (folded_unchanged _ hc)
    · simpa only [Records.newLaw, dite_eq_left hc] using (R.layer t φ hc).uniform
  π ρ e := upCoeff W r ρ / upPoly W r * (R.coef e ρ * r)
  π_nonneg ρ e := by
    apply mul_nonneg (div_nonneg (upCoeff_nonneg W hr _) (zero_le_one.trans (one_le_upPoly W hr)))
    cases e
    · exact mul_nonneg (R.cs_nonneg _) hr
    · exact mul_nonneg (R.ca_nonneg _) hr
  bracket ρ hc e := by
    have hω := div_nonneg (upCoeff_nonneg W hr ρ) (zero_le_one.trans (one_le_upPoly W hr))
    have h := bracket_smul (form_bracket R hr ρ hc e) hω
    unfold upperDelta recordChange
    rw [hc, smul_smul, ← div_eq_inv_mul, changePart_smul]
    simpa only [smul_smul] using h

/-- The canonical bracket coefficient for every record, including all folded
deletions, retains the reweighted polynomial in the denominator. -/
theorem Records.prices (W : UpperWeights) (hr : 0 ≤ r) (ρ : UpIdx) :
    let l := upperLedger W R.cs R.ca R.cs_nonneg R.ca_nonneg
    ((R.inputs W hr).piT ρ .sym, (R.inputs W hr).piT ρ .skew) =
      (l.symCoef r ρ / upPoly W r, l.skewCoef r ρ / upPoly W r) := by
  dsimp only
  cases hf : upperFate ρ with
  | changed =>
    simp only [UpperAtomInputs.piT, hf, ↓reduceIte]
    exact Prod.ext (changed_sym_coef_eq W _ _ _ _ r hf) (changed_skew_coef_eq W _ _ _ _ r hf)
  | deleted =>
    obtain ⟨hs, ha⟩ := deleted_coef_eq W R.cs R.ca R.cs_nonneg R.ca_nonneg r hf
    simp only [UpperAtomInputs.piT, hf, reduceCtorEq, ↓reduceIte, hs, ha, zero_div]
  | kept =>
    simp only [UpperAtomInputs.piT, RecordLedger.symCoef, RecordLedger.skewCoef, upperLedger,
      hf, reduceCtorEq, ↓reduceIte, zero_div]

end Sarkozy.RecordInduction.UpperRepair
