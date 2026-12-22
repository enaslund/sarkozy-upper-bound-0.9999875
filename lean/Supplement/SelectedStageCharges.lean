module

public import Supplement.PhysicalBlocks
public import Supplement.ClosingPaper
public import Sarkozy.PaperNumbers.FirstStage

/-! Selected first-stage and Gram prices with the physical block normalizer
retained inside every degree charge. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StageCharges

open Finset Sarkozy.PartV Sarkozy.BlockRows Sarkozy.PartVLaws Sarkozy.FirstStagePaper
  Sarkozy.GramBracketPaper Sarkozy.PaperNumbers Sarkozy.MiddleRecords Sarkozy.BlockSpecPaper
  Sarkozy.PartVRecords Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.TheoremC
  Sarkozy.BlockAdapter Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordExpansion

local notation "mapB" => paperBlockOf PaperNumbers.paperCell
local notation "inputs" => paperIn PaperNumbers.paperCell
local notation "rB" => BlockSpecPaper.blockScale

noncomputable def p2 (i : Fin 33) : ℝ := 4 * (pieceWeights i).v .D
noncomputable def p3 (i : Fin 33) : ℝ := 2 * |(pieceInputs i).f₁ + (pieceInputs i).h₁| * (pieceWeights i).v .D
noncomputable def sharp3 (i : Fin 33) : ℝ :=
  ((pieceWeights i).v .S + (pieceWeights i).v .D) *
    PartVRecords.knew (1 / (pieceStart i : ℝ)) (1 / Real.sqrt (pieceStart i : ℝ))
noncomputable def variation2 (i : Fin 33) : ℝ := 2 * ((pieceWeights i).v .S + (pieceWeights i).v .D)
noncomputable def gram2 (i : Fin 33) : ℝ := 2 * (pieceWeights i).v .D
noncomputable def gram3 (i : Fin 33) : ℝ :=
  2 * (pieceWeights i).v .D * ((pieceInputs i).f₁ + (pieceInputs i).h₁) +
    12 * (pieceWeights i).w .S / (1 - 3 / (pieceStart i : ℝ))

noncomputable def normalizer (b : Blk) : ℝ :=
  match blockSite b with
  | .inl i => (midPoly (pieceWeights i) (rB b))⁻¹
  | .inr _ => 1

noncomputable def charge (k : ℕ) (i : Fin 33) : ℝ :=
  blockCharge (fun (b : Blk) => normalizer b * paperSelAt (paperAtomMap mapB) decay (.inr b)) k i

noncomputable def total (α β : Fin 33 → ℝ) : ℝ :=
  ∑ i, (α i * charge 2 i + β i * charge 3 i)

private def LocalBound (b : Blk) (s : Site) (sel P : ℝ) (D V : Fin 2 → ℝ) (U : ℝ) : Prop :=
  P ≤ siteLin p2 p3 b (normalizer b * sel) s ∧
  (∀ j, D j ≤ siteLin 0 sharp3 b (normalizer b * sel) s) ∧
  (∀ j, V j ≤ siteLin variation2 0 b (normalizer b * sel) s) ∧
  U ≤ siteLin gram2 gram3 b (normalizer b * sel) s

private theorem middle_prices (A : LocalInputs) (hW : Target.Weil) (b : Blk) (i : Fin 33)
    (hs : blockSite b = .inl i) (s : Root) (H : RootBounds b i (blockNonempty hW b) s)
    {sel : ℝ} (hsel : 0 ≤ sel) :
    let S := middle A hW b i hs s H
    LocalBound b (.inl i) sel ((specStage hW inputs S).pvar sel)
      ((specStage hW inputs S).dTag sel) ((specStage hW inputs S).vTag sel)
      (specUprice inputs S sel) := by
  let hne := blockNonempty hW b
  let W := pieceWeights i
  let I := pieceInputs i
  let r := rB b
  let N := (midPoly W r)⁻¹
  let L := s.law (primes b) hne
  let h := classThree_blockPrimes (blockOf := mapB) b
  let hr : 0 ≤ r := (blockScale_pos b).le
  let G := middleFrame (primes b) hne L W I hr (blockLeast b) h
  let R := (rows A b i hs hne s).2
  let hd := blockConst_nonneg ((inputs).hX b) ((inputs).bmin b)
  let M := middleStage (primes b) hne L W I hr (blockLeast b) h R hd ((inputs).sharp b hne)
  have hn : normalizer b = N := by simp only [normalizer, hs, N, W, r]
  have hP1 : 0 ≤ N := inv_nonneg.mpr (zero_le_one.trans (one_le_midPoly W hr))
  have hX := paperIn_X (cell := PaperNumbers.paperCell) hs
  have hP : M.pvar sel ≤ siteLin p2 p3 b (normalizer b * sel) (.inl i) := by
    rw [show M.pvar sel = _ from middleStage_pvar _ _ _ _ _ _ _ _ _ _ _ sel, hn]
    unfold coefD coefG
    change (4 * |N * (W.v .D * r^2)| + 2 * |N * ((I.f₁ + I.h₁) * r) * (W.v .D * r^2)|) * sel ≤ _
    simp only [abs_mul, abs_of_nonneg hP1, abs_of_nonneg (W.v_nonneg .D), abs_of_nonneg hr,
      abs_of_nonneg (pow_nonneg hr 2)]
    change _ ≤ (4 * W.v .D * r^2 + 2 * |I.f₁ + I.h₁| * W.v .D * r^3) * (N*sel)
    apply le_of_eq
    ring
  have hD (j : Fin 2) : M.dTag sel j ≤ siteLin 0 sharp3 b (normalizer b * sel) (.inl i) := by
    rw [show M.dTag sel j = _ from middleStage_dTag _ _ _ _ _ _ _ _ _ _ _ sel j, hn]
    change N * ((W.v .S + W.v .D) * (rB b) ^ 2) *
      blockConst ((inputs).X b) (blockLeast b) * sel ≤ _
    rw [hX]
    have he := blockConst_scale b (pieceStart i)
    change _ ≤ (0 * _ + ((W.v .S + W.v .D) * _) * (rB b)^3) * (N*sel)
    rw [zero_mul, zero_add]
    apply le_of_eq
    linear_combination N * (W.v .S + W.v .D) * sel * he
  have hV (j : Fin 2) : M.vTag sel j ≤ siteLin variation2 0 b (normalizer b * sel) (.inl i) := by
    rw [show M.vTag sel j = _ from middleStage_vTag _ _ _ _ _ _ _ _ _ _ _ sel j, hn]
    change 2 * (N * ((W.v .S + W.v .D) * r^2)) * sel ≤
      (2*(W.v .S + W.v .D)*r^2 + 0*r^3) * (N*sel)
    apply le_of_eq
    ring
  have hU : N * (2 * W.v .D * r^2 + 2 * W.v .D * (I.f₁+I.h₁) * r^3 +
      12 * W.w .S * r / ((blockLeast b:ℝ)-3)) * sel ≤
      siteLin gram2 gram3 b (normalizer b * sel) (.inl i) := by
    have hc := G.r_div_le (blockScale_sq_mul b) (three_lt_X inputs b) ((inputs).hXb b)
    change r / ((blockLeast b:ℝ)-3) ≤ r^3 / (1-3/((inputs).X b)) at hc
    rw [hX] at hc
    have h12 : 0 ≤ 12*W.w .S := mul_nonneg (by norm_num) (W.w_nonneg .S)
    have hratio := mul_le_mul_of_nonneg_left hc h12
    rw [hn]
    change _ ≤ (2 * W.v .D * r^2 + (2 * W.v .D * (I.f₁+I.h₁) + 12 * W.w .S / _) * r^3) * (N*sel)
    calc _ ≤ N * (2 * W.v .D * r^2 + 2 * W.v .D * (I.f₁+I.h₁) * r^3 +
              12*W.w .S * (r^3 / (1-3/(pieceStart i:ℝ)))) * sel := by
               apply mul_le_mul_of_nonneg_right _ hsel
               apply mul_le_mul_of_nonneg_left _ hP1
               have hδ : 12*W.w .S * r / ((blockLeast b:ℝ)-3) ≤
                   12*W.w .S*(r^3/(1-3/(pieceStart i:ℝ))) := by
                 rw [mul_div_assoc]
                 exact hratio
               linarith only [hδ]
         _ = _ := by ring
  cases s <;> exact ⟨hP,hD,hV,hU⟩

private theorem site_prices (A : LocalInputs) (hW : Target.Weil) (b : Blk)
    {sel : ℝ} (hsel : 0 ≤ sel) : ∀ v (hv : blockSite b = v),
    let S := selectedSite A hW b v hv
    LocalBound b v sel ((specStage hW inputs S).pvar sel)
      ((specStage hW inputs S).dTag sel) ((specStage hW inputs S).vTag sel) (specUprice inputs S sel)
  | .inl i, hs => middle_prices A hW b i hs _ _ hsel
  | .inr _, _ => ⟨(trivial_prices _ _ _ sel 0).1.le, fun j => (trivial_prices _ _ _ sel j).2.1.le,
      fun j => (trivial_prices _ _ _ sel j).2.2.le, le_rfl⟩

private theorem grouped (α β : Fin 33 → ℝ) (price : PaperAtom Blk → ℝ)
    (hz : ∀ q, price (.inl q) = 0)
    (hc : ∀ b, price (.inr b) ≤ siteLin α β b
      (normalizer b * paperSelAt (paperAtomMap mapB) decay (.inr b)) (blockSite b)) :
    ∑ q, price q ≤ total α β := by
  unfold total charge
  rw [← sum_siteLin, Fintype.sum_sum_type]
  simp only [hz, sum_const_zero, zero_add]
  exact sum_le_sum fun b _ => hc b

/-- All four totals are bounded by the normalized degree-two and degree-three
charges of the actual selected partition at the exponent used by the endpoint. -/
theorem bounds (A : LocalInputs) (hW : Target.Weil) (hMR : Target.MovingRoot) (hFour : Target.FourCycle)
    (F : PhysicalRecords hW hMR hFour (spec A hW) inputs (gramInputs A hW)) :
    F.toData.FS.P ≤ total p2 p3 ∧ (∀ j : Fin 2, F.toData.FS.dT j ≤ total 0 sharp3) ∧
    (∀ j : Fin 2, F.toData.FS.vT j ≤ total variation2 0) ∧
    F.toData.GB.U₀ ≤ total gram2 gram3 := by
  let sel := paperSelAt (paperAtomMap mapB) decay
  let t := TailCorrCore.tailInputsCorr hW hMR hFour
  let S := paperStage mapB hW (spec A hW) t inputs
  let T := paperGram mapB hW (spec A hW) t inputs (gramInputs A hW)
  have hp (q : PaperAtom Blk) : 0 ≤ sel q :=
    zero_le_one.trans (one_le_paperSelAt _ (by norm_num [decay]) q)
  have hb (b : Blk) := site_prices A hW b (hp (.inr b)) _ rfl
  refine ⟨?_, fun j => ?_, fun j => ?_, ?_⟩
  · have he : F.toData.FS.P = ∑ q, (S q).pvar (sel q) :=
      firstStagePaper_P (blockOf := mapB) decay sel hW (spec A hW) t inputs
    rw [he]
    exact grouped p2 p3 _ (fun q => (trivial_prices _ _ _ (sel (.inl q)) 0).1) fun b => (hb b).1
  · have he : F.toData.FS.dT j = ∑ q, (S q).dTag (sel q) j :=
      firstStagePaper_dT (blockOf := mapB) decay sel hW (spec A hW) t inputs j
    rw [he]
    exact grouped 0 sharp3 _ (fun q => (trivial_prices _ _ _ (sel (.inl q)) j).2.1) fun b => (hb b).2.1 j
  · have he : F.toData.FS.vT j = ∑ q, (S q).vTag (sel q) j :=
      firstStagePaper_vT (blockOf := mapB) decay sel hW (spec A hW) t inputs j
    rw [he]
    exact grouped variation2 0 _ (fun q => (trivial_prices _ _ _ (sel (.inl q)) j).2.2) fun b => (hb b).2.2.1 j
  · have he : F.toData.GB.U₀ = ∑ q, (T q).uprice (sel q) :=
      gramBracketPaper_U₀ (blockOf := mapB) decay sel hW (spec A hW) t inputs (gramInputs A hW)
    rw [he]
    apply grouped gram2 gram3
    · intro q
      exact paperGram_uprice hW (spec A hW) t inputs (gramInputs A hW) (.inl q) (sel (.inl q))
    · intro b
      calc _ = specUprice inputs (spec A hW b) (sel (.inr b)) :=
                paperGram_uprice hW (spec A hW) t inputs (gramInputs A hW) (.inr b) (sel (.inr b))
           _ ≤ _ := (hb b).2.2.2

end Sarkozy.RecordInduction.Selected.StageCharges
