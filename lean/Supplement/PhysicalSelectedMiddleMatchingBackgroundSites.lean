module

public import Supplement.PhysicalSelectedMiddleMatchingReflectionLaw
public import Sarkozy.PartVLaws.InvariantFrame
public import Sarkozy.OpsSteps.Bridges

/-! Invariance under the matching witness’s *actual* common slot maps of the
three physical middle root geometries, the upper reference, square-clique
prefix and paper tail. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.BlockSpecPaper
  Sarkozy.GramBracketPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.Envelopes Sarkozy.EnvelopeSteps Sarkozy.Labellings Sarkozy.BlockFrame MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem slot_map : ∀ k : Fin 6,∃ l : Fin 6,∀ v : Slot,slotEquiv k v=slotG l v := by decide +kernel

private def chamberPerm (k : Fin 6) : Chamber ≃ Chamber where
  toFun := chartSlot k
  invFun := chartSlot (reverseChamber k)
  left_inv u := by
    have h : ∀j v,chartSlot (reverseChamber j) (chartSlot j v)=v := by decide +kernel
    exact h k u
  right_inv u := by
    have h : ∀j v,chartSlot j (chartSlot (reverseChamber j) v)=v := by decide +kernel
    exact h k u

private theorem push_of_G {X : Type} [Fintype X] (μ : FiniteLaw (Slot→X))
    (h : ∀k f,μ.expect (fun z=>f (z ∘ slotG k))=μ.expect f) (k : Fin 6) :
    slotPush (slotEquiv k) (signedIntegral μ.weight)=signedIntegral μ.weight := by
  apply LinearMap.ext
  intro f
  obtain ⟨l,hl⟩:=slot_map k
  rw [slotPush_apply,←FiniteLaw.expect_eq_signedIntegral,←FiniteLaw.expect_eq_signedIntegral]
  rw [show (slotEquiv k : Slot→Slot)=slotG l by exact funext hl]
  exact h l f

theorem spec_reference_invariant (w : Target.Weil) (b : Blk) (S : PaperBlockSpec blockMap b) (k : Fin 6) :
    slotPush (slotEquiv k) (signedIntegral (S.toAtom w).law.weight)=signedIntegral (S.toAtom w).law.weight := by
  apply push_of_G
  intro l f
  cases S with
  | upper U => exact upperBlockReference_slotG_inv (primes b) _ U.W U.hr.le l f
  | middleUniform M => exact middleBlockReference_uniform_Rinv (primes b) M.hne M.W M.hr l f
  | middleIndividual M => exact middleBlockReference_individual_Rinv (primes b) M.hne M.u M.W M.hr l f
  | middleCoherent M => exact middleBlockReference_coherent_Rinv (primes b) M.hne M.D M.hD M.u M.hη M.W M.hr l f

theorem clique_background (q : PrefixCoord) (k : Fin 6) :
    slotPush (slotEquiv k) (signedIntegral (prefixAtomLaw blockMap q).weight)=signedIntegral (prefixAtomLaw blockMap q).weight := by
  apply LinearMap.ext
  intro f
  rw [slotPush_apply,←FiniteLaw.expect_eq_signedIntegral,←FiniteLaw.expect_eq_signedIntegral]
  simp only [prefixAtomLaw,singletonAtomLaw_expect]
  exact prefixLaw_perm_inv q.1.1 (chamberPerm k) (fun z=>f (fun v j=>prefixRingEquiv blockMap q j (z v)))

theorem tail_background (p : ℕ) [NeZero p] (k : Fin 6) :
    slotPush (slotEquiv k) (signedIntegral (tailFamilyFrom PartV.P4 p).weight)=signedIntegral (tailFamilyFrom PartV.P4 p).weight := by
  rw [tailFamilyFrom]
  split
  · rename_i h
    let _ : Fact p.Prime := ⟨h.1⟩
    split
    · rename_i hn
      exact push_of_G (tailLaw p hn) (tailLaw_slotG_inv p hn) k
    · apply LinearMap.ext
      intro f
      rw [slotPush_apply,←FiniteLaw.expect_eq_signedIntegral,←FiniteLaw.expect_eq_signedIntegral]
      exact uniform_expect_equiv ((slotEquiv k).symm.arrowCongr (Equiv.refl (ZMod p))) f
  · apply LinearMap.ext
    intro f
    rw [slotPush_apply,←FiniteLaw.expect_eq_signedIntegral,←FiniteLaw.expect_eq_signedIntegral]
    exact uniform_expect_equiv ((slotEquiv k).symm.arrowCongr (Equiv.refl (ZMod p))) f

private theorem gram_iff_slotR {X : Type} [Fintype X] [DecidableEq X] (K : SlotMeasure X) :
    slotPush (slotEquiv 1) K=K ↔ SlotInv (slotR 5) K := by
  rw [show slotEquiv 1=slotREquiv 5 by apply Equiv.ext; exact (by decide +kernel : ∀v : Slot,slotEquiv 1 v=slotREquiv 5 v)]
  exact Sarkozy.OpsSteps.slotPush_eq_iff_slotInv 5 K

theorem spec_background_reflected (w : Target.Weil) (b : Blk) (S : PaperBlockSpec blockMap b)
    (hP : specProtects S) (hμ : reservedCut.Positive (signedIntegral (S.toAtom w).law.weight)) :
    let N:=(specGram w firstInputs S hP hμ).N₀
    slotPush (slotEquiv 1) N=N := by
  dsimp only
  cases S with
  | upper U => exact spec_reference_invariant w b (.upper U) 1
  | middleUniform M =>
    apply (gram_iff_slotR _).mpr
    exact Nbr0_slotR5_inv (middleFrame (primes b) M.hne (uniformRoot (primes b) M.hne) M.W M.I M.hr (firstInputs.bmin b) (classThree_blockPrimes b))
      (middleBlock_oneLayerExch _ M.hne _) (middleBlock_datumHyp₂ _ M.hne) (middleBlock_datumHyp₁ _ M.hne)
  | middleIndividual M =>
    apply (gram_iff_slotR _).mpr
    exact Nbr0_slotR5_inv (middleFrame (primes b) M.hne (individualBlockRoot _ M.u M.hne.L2) M.W M.I M.hr (firstInputs.bmin b) (classThree_blockPrimes b))
      (middleBlock_oneLayerExch _ M.hne _) (middleBlock_datumHyp₂_individual _ M.hne M.u) (middleBlock_datumHyp₁ _ M.hne)
  | middleCoherent M =>
    apply (gram_iff_slotR _).mpr
    exact Nbr0_slotR5_inv (middleFrame (primes b) M.hne (coherentBlockRoot _ M.D M.u M.hη M.hne.L2) M.W M.I M.hr (firstInputs.bmin b) (classThree_blockPrimes b))
      (middleBlock_oneLayerExch _ M.hne _) (middleBlock_datumHyp₂_coherent _ M.hne M.D M.hD M.u M.hη) (middleBlock_datumHyp₁ _ M.hne)

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
