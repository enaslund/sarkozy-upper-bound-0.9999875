module

public import Supplement.PhysicalProductionSharpFibre

/-! The fibre-and-price premise of the coupled sharp estimate at the actual square-step
test. Both sets of selected labels are averaged with their original multiplicities. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.Structured Sarkozy.Functional Sarkozy.FourierArithmetic Sarkozy.BracketEnergy
  Sarkozy.PaperFrame Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.TheoremC
  Sarkozy.DensityUpgrade Sarkozy.DensityMoments Sarkozy.DensityFibre Sarkozy.BlockFrame

/-- A selected alphabet may be split into sharp and spectator labels without changing
the uniform average of a function of those labels. -/
theorem coupled_selected_mean {J : Type} [Fintype J] [DecidableEq J] {X Y : J → Type}
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] [∀ j, Nonempty (X j)]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] [∀ j, Nonempty (Y j)]
    (e : ∀ j, Y j ≃ X j) (E : Finset J) (S : Finset {b // b ∈ E})
    (g : (∀ b : {b // b ∈ E}, X b) → ℝ) (F : (∀ j, Y j) → ℝ)
    (hg : ∀ y : ∀ j, X j, g (selLabel E y) = F (fun j => (e j).symm (y j))) :
    coupledMean (fun q : (∀ b : {b' // b' ∈ S}, X b.1.1) × (∀ b : {b' // b' ∉ S}, X b.1.1) =>
      g (joinLabels S q.1 q.2)) = (FiniteLaw.uniform (∀ j, Y j)).expect F := by
  classical
  let μ (v : (∀ b : {b // b ∈ E}, X b) × (∀ b : {b // b ∉ E}, X b)) := g v.1
  have one : coupledMean (fun q : (∀ b : {b' // b' ∈ S}, X b.1.1) × (∀ b : {b' // b' ∉ S}, X b.1.1) => g (joinLabels S q.1 q.2)) =
      (FiniteLaw.uniform _).expect g := by
    rw [coupledMean,← FiniteLaw.expect_uniform]
    exact DensityMoments.expect_uniform_equiv (splitPoint S).symm g
  rw [one]
  have two : (FiniteLaw.uniform _).expect μ = (FiniteLaw.uniform _).expect g := by
    rw [← FiniteLaw.uniform_product,FiniteLaw.expect_product]
    simp only [μ,FiniteLaw.expect_const]
  calc _ = (FiniteLaw.uniform _).expect μ := two.symm
       _ = (FiniteLaw.uniform (∀ j, X j)).expect (fun y => g (selLabel E y)) :=
         (DensityMoments.expect_uniform_equiv (splitPoint E) μ).symm
       _ = (FiniteLaw.uniform _).expect (fun y => F (fun j => (e j).symm (y j))) :=
         FiniteLaw.expect_congr _ hg
       _ = _ := DensityMoments.expect_uniform_equiv (Equiv.piCongrRight fun j => (e j).symm) F

theorem normalized_slot_root {Z K Y C P x α θ a : ℝ} (hZ : 0 ≤ Z) (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (hP : 0 ≤ P) (hx : 0 ≤ x) (hα : 0 < α) (hlow : C*α^θ ≤ Y)
    (hb : Z ≤ K*C*P^a*x^θ) :
    Z^((1:ℝ)/72) ≤ ((K*Y)^((1:ℝ)/72)*P^(a/72))*(x/α)^(θ/72) := by
  have hxα : 0 ≤ (x/α)^θ := Real.rpow_nonneg (div_nonneg hx hα.le) _
  have heq : x^θ = α^θ * (x/α)^θ := by
    rw [Real.div_rpow hx hα.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hα θ)]
  have hbound : Z ≤ (K*Y*P^a)*(x/α)^θ := by
    calc Z ≤ (K*C*P^a)*x^θ := hb
         _ = (K*(C*α^θ)*P^a)*(x/α)^θ := by rw [heq]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
           (mul_le_mul_of_nonneg_left hlow hK) (Real.rpow_nonneg hP _)) hxα
  have h := Real.rpow_le_rpow hZ hbound (by norm_num : 0 ≤ (1:ℝ)/72)
  rw [Real.mul_rpow (mul_nonneg (mul_nonneg hK hY) (Real.rpow_nonneg hP _)) hxα,
    Real.mul_rpow (mul_nonneg hK hY) (Real.rpow_nonneg hP _),← Real.rpow_mul hP,
    ← Real.rpow_mul (div_nonneg hx hα.le)] at h
  convert h using 1
  ring_nf

section Data

variable {J : Type} [Fintype J] [DecidableEq J] (m : J → ℕ) [∀ j, NeZero (m j)]
    (E : Finset J) (B : Finset ℤ) (d : SlotDatum)

omit [∀ j, NeZero (m j)] in
theorem slot_fibre_nonneg (x : ResidueSpace m) :
    0 ≤ fibreDensity m E x d.2.1 B d.2.2.2 d.2.2.1 := by unfold fibreDensity; positivity

omit [∀ j, NeZero (m j)] [Fintype J] [DecidableEq J] in
theorem slot_datum_nonneg (L : ℕ) : 0 ≤ datumPrice m E L d := by unfold datumPrice; positivity

omit [∀ j, NeZero (m j)] in
theorem slot_fibre_congr {x y : ResidueSpace m} (h : ∀ b ∈ E, x b = y b) :
    fibreDensity m E x d.2.1 B d.2.2.2 d.2.2.1 =
      fibreDensity m E y d.2.1 B d.2.2.2 d.2.2.1 := by
  have hf (j : ℤ) : InFibre m E x d.2.1 j ↔ InFibre m E y d.2.1 j := by
    constructor <;> rintro ⟨hs,hr⟩ <;> refine ⟨hs,fun b hb => ?_⟩
    · exact (hr b hb).trans (h b hb)
    · exact (hr b hb).trans (h b hb).symm
  simp only [fibreDensity,hf]

end Data

section Price

variable {a : ℝ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ b, NeZero (m₀ b)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {T : ℕ → Type} [∀ L, Fintype (T L)] [∀ L, DecidableEq (T L)]
  {p : ∀ L, T L → ℕ} [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] [DecidableEq P] {pr h : P → ℕ} [∀ q, NeZero (pr q ^ h q)]
  {Et : Type} [Fintype Et] [DecidableEq Et]

/-- Uniform average over the two portions of the selected block alphabet. -/
noncomputable def termCoupledMean (D : TheoremCBlock.ComparisonData a m₀ blk p pr h Et) (L : ℕ)
    (φ : ∀ b, HPiece D L b)
    (g : (∀ b : {b // b ∈ hTermAtoms D L φ}, BlockFrame.BlockLabel m₀ blk p L b) → ℝ) : ℝ :=
  coupledMean (fun q : HSharpLabels D L φ × HSpecLabels D L φ => g (joinLabels (hTermSharp D L φ) q.1 q.2))

omit [DecidableEq P] in
theorem termCoupledMean_eq (D : TheoremCBlock.ComparisonData a m₀ blk p pr h Et) (L : ℕ) (φ : ∀ b, HPiece D L b)
    {Y : BlockAtom Bk T L → Type} [∀ b, Fintype (Y b)] [∀ b, DecidableEq (Y b)] [∀ b, Nonempty (Y b)]
    (e : ∀ b, Y b ≃ BlockFrame.BlockLabel m₀ blk p L b)
    (g : (∀ b : {b // b ∈ hTermAtoms D L φ}, BlockFrame.BlockLabel m₀ blk p L b) → ℝ)
    (F : (∀ b, Y b) → ℝ) (hF : ∀ y, g (selLabel (hTermAtoms D L φ) y) = F (fun j => (e j).symm (y j))) :
    termCoupledMean D L φ g = (FiniteLaw.uniform (∀ b, Y b)).expect F :=
  coupled_selected_mean e _ _ g F hF

omit [DecidableEq P] in
/-- Convert diagonal energies and uniform fibre means into the sharp-coupling hypothesis. -/
theorem hfibre_price (D : TheoremCBlock.ComparisonData a m₀ blk p pr h Et) (L : ℕ) (φ : ∀ b, HPiece D L b)
    (g : Slot → (∀ b, BlockFrame.BlockLabel m₀ blk p L b) → ℝ) (θ a' K Y C α : ℝ)
    (hd : Slot → (∀ b : {b // b ∈ hTermAtoms D L φ}, BlockFrame.BlockLabel m₀ blk p L b) → ℝ)
    (P0 avg : Slot → ℝ) (hK : 0 ≤ K) (hY : 0 ≤ Y) (hα : 0 < α) (hlow : C*α^θ ≤ Y)
    (hP : ∀ v, 0 ≤ P0 v) (hdn : ∀ v z, 0 ≤ hd v z)
    (hZ : ∀ v z, termOutsideDiagonal D L φ (g v) z ≤ K*C*(P0 v)^a'*(hd v z)^θ)
    (hmean : ∀ v, termCoupledMean D L φ (fun z => hd v z/α) = avg v/α) :
    HFibrePrice D L φ g θ (K*Y*((∏ v, P0 v^(a'/72)) * ∏ v, (avg v/α)^(θ/72))) := by
  let bv (v : Slot) := (K*Y)^((1:ℝ)/72) * P0 v^(a'/72)
  refine ⟨fun v x y => hd v (joinLabels (hTermSharp D L φ) x y) / α,bv,
    fun v x y => div_nonneg (hdn v _) hα.le,fun v => mul_nonneg (Real.rpow_nonneg (mul_nonneg hK hY) _)
      (Real.rpow_nonneg (hP v) _),?_,?_⟩
  · intro v x y
    have hn := (hTermOutside_holder D L φ).1 (fun w => g v (joinLabels (hTermAtoms D L φ)
      (joinLabels (hTermSharp D L φ) x y) w))
    exact normalized_slot_root hn hK hY (hP v) (hdn v _) hα hlow (hZ v _)
  · unfold termCoupledMean at hmean
    simp only [bv,prod_mul_distrib,prod_slot_rpow (K*Y) (mul_nonneg hK hY),hmean,mul_assoc,le_refl]

end Price
end Sarkozy.RecordInduction.Production

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Comparison Sarkozy.Structured
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre
  Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.IndexSupport Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.DensityUpgrade Sarkozy.DensityMoments

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

/-- The unchanged physical absolute weights of the sharp and spectator labels give the
exact one-slot fibre-density mean on the current interval. -/
theorem sharp_fibre_mean (L : ℕ) (B : Finset ℤ) (φ : ∀ b, HPiece D L b) (d : Slot → SlotDatum)
    (α : ℝ) (v : Slot) :
    let E := hTermAtoms D L φ
    termCoupledMean D L φ (fun z =>
      fibreDensity (mods L) E (sharpFibreLabel L E z) (d v).2.1 B (d v).2.2.2 (d v).2.2.1 / α) =
      paperMeanDensity (FiniteLaw.uniform Unit) B (fun v => (d v).1) (fun v => (d v).2.2.1)
        (fun _ v => (d v).2.2.2) (fun _ v => (d v).2.1) v / α := by
  intro E
  let e := crtAtomEquiv (m₀ := paperM0) (p := paperTail) blocks (prefix_pairwise (paper_pairwise L)) L
  let f (y : ResidueSpace (mods L)) := fibreDensity (mods L) E y (d v).2.1 B (d v).2.2.2 (d v).2.2.1 / α
  let g z := f (sharpFibreLabel L E z)
  have hP (y : ∀ b, BlockFrame.BlockLabel paperM0 blocks paperTail L b) : g (selLabel E y) =
      f (fun j => (e j).symm (y j)) := by
    apply congrArg (· / α)
    apply slot_fibre_congr (mods L) E B (d v)
    intro b hb
    simp only [sharpFibreLabel,hb,↓reduceDIte,selLabel,e]
  have he := termCoupledMean_eq D L φ e g f hP
  apply he.trans
  simp only [f,div_eq_mul_inv,FiniteLaw.expect_mul_const,uniform_fibreDensity,paperMeanDensity,FiniteLaw.expect_const]

/-- The physical square-step test has its full coupled fibre price for every small
nonempty selection at the published density exponent. -/
theorem production_sharp_fibre_price :
    Param.AtCounterexamples params (productionData H).Y (fun L B => ∀ (φ : ∀ b, HPiece D L b)
      (u : Chamber → reservedCut.Half) (i : IntervalChoice) (j : Chamber → QueryDepth paperPr paperH)
      (ω : PhysicalQueryIndices),
      let E := hTermAtoms D L φ
      let d := physicalDatum H L u i j ω
      E.Nonempty →
      (∏ b, ((if b ∈ E then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ) : ℝ)) ≤
        ((blockScale*L:ℕ):ℝ)^stageTau →
      HFibrePrice D L φ (sharpModelInput L B E d) params.densityExponent
        ((1+scaleU blockScale M₀ Qc stageTau L) * (productionData H).Y L B * slotMeanPrice (mods L) E L B d)) := by
  filter_upwards [production_sharp_slot_bound H] with L hs
  intro C hC hind B hB hY φ u i j ω E d hn hsmall
  let α := density (blockScale*L) B
  let K := 1+scaleU blockScale M₀ Qc stageTau L
  have hleast : IsLeastCounterexample (productionData H).Y decay params.densityExponent C L B := ⟨hB,hY,hind⟩
  have hα : 0 < α := hleast.density_pos (by norm_num [params]) (dataY_empty D L).le
  have hK : 0 ≤ K := by dsimp only [K]; linarith [scaleU_nonneg blockScale M₀ Qc stageTau L]
  have hZ := hs C hC hind B hB hY φ u i j ω hn hsmall
  let hd v z := fibreDensity (mods L) E (sharpFibreLabel L E z) (d v).2.1 B (d v).2.2.2 (d v).2.2.1
  let avg := paperMeanDensity (FiniteLaw.uniform Unit) B (fun v => (d v).1) (fun v => (d v).2.2.1)
    (fun _ v => (d v).2.2.2) (fun _ v => (d v).2.1)
  have hh := hfibre_price D L φ (sharpModelInput L B E d) params.densityExponent decay K ((productionData H).Y L B)
    (C*(L:ℝ)^(-decay)) α hd (fun v => datumPrice (mods L) E L (d v)) avg hK
    (Param.counterexample_pos params hC hY).le hα hY.le
    (fun v => slot_datum_nonneg (mods L) E (d v) L) (fun v z => slot_fibre_nonneg (mods L) E B (d v) _)
    (fun v z => by simpa only [K,hd,mul_assoc] using hZ v z) (sharp_fibre_mean H L B φ d α)
  have hp : slotMeanPrice (mods L) E L B d = (∏ v, (datumPrice (mods L) E L (d v))^(decay/72)) *
      ∏ v, (avg v/α)^(params.densityExponent/72) := by
    simp only [slotMeanPrice,mainPrice,filter_true_of_mem fun _ _ => trivial]
    rfl
  rw [hp]
  exact hh

end Sarkozy.RecordInduction.Selected.Repair
