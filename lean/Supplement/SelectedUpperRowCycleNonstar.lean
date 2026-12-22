module

public import Supplement.SelectedUpperRowCycleCollision

/-! The 51 nonstars of the six-cycle have acyclic two-edge extraction witnesses. -/
@[expose] public section

open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows
  Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime]

private theorem mem_cross (a b : Fin 3) : (a,b) ∈ Coll.pairSet sign ↔ a≠b := by
  simp [Coll.pairSet,sign]

private theorem no_rectangle : ∀ a b c d : Fin 3, a ≠ c → b ≠ d →
    (a,b) ∈ Coll.pairSet sign → (c,d) ∈ Coll.pairSet sign →
    (a,d) ∈ Coll.pairSet sign → (c,b) ∉ Coll.pairSet sign := by
  intro a b c d
  simp only [mem_cross]
  omega

theorem acyclic {S : Finset (Fin 3 × Fin 3)} {w : Fin 2 → Fin 3 × Fin 3}
    (hS : S ⊆ Coll.pairSet sign) (h : IsWitness S S ∅ w) :
    IsAcyclicWitness (witnessIdx S w) := by
  apply (isAcyclicWitness_iff (witnessIdx_diag h.mem)).mpr
  intro π hπ
  have h0 := mem_witnessIdx.mp (hπ 0)
  have h1 := mem_witnessIdx.mp (hπ 1)
  have hne : π 0 ≠ π 1 := fun e => (by decide : (0:Fin 2)≠1) (π.injective e)
  rcases (show π 0=0 ∨ π 0=1 by omega) with e0|e0
  · have e1 : π 1=1 := by omega
    apply Equiv.ext; intro i
    change π i = i
    fin_cases i <;> assumption
  · have e1 : π 1=0 := by omega
    rw [e0] at h0
    rw [e1] at h1
    exact False.elim ((no_rectangle _ _ _ _ (fun e => (by decide : (0:Fin 2)≠1) (h.injective_fst e))
      (fun e => (by decide : (0:Fin 2)≠1) (h.injective_snd e))
      (hS (h.mem 0)) (hS (h.mem 1)) (hS h0)) (hS h1))

private theorem factor_price (hp : 10^14 ≤ p) {z : ℕ} (hz : z ≤ 3) (V W : Finset (Fin 3))
    (hV : V.card=2) (hW : W.card=2) :
    Real.sqrt (peFactor p 3 z 0 (noPins p) ∅ V W (univ \ V) (univ \ W)) /
      (1-ePin p 3 z 0)^2 ≤ 101/100 := by
  have he := small_count hp hz
  have h0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))) (inv_sqrt_le hp) 2
  have hden : (1-1/10000:ℝ)^2 ≤ (1-ePin p 3 z 0)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [he.2.1]) 2
  have hf : peF p 3 z 0 0 0 ≤ 1001/1000 := by
    apply (peF_le h0 (he.2.1.trans_lt (by norm_num)) 0 0).trans
    rw [div_le_iff₀ (by linarith [he.2.1])]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,mul_one]
    linarith [he.2.1]
  have hV' : (univ \ V).card=1 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hV]
  have hW' : (univ \ W).card=1 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hW]
  have hf0 := peF_nonneg h0 (he.2.1.trans_lt (by norm_num)) 0 0
  have hfac : peFactor p 3 z 0 (noPins p) ∅ V W (univ \ V) (univ \ W) =
      (peF p 3 z 0 0 0)^2 := by
    have hun (A : Finset (Fin 3)) : A ∪ (univ \ A) = univ := by ext x; simp
    rw [peFactor,hun,hun]
    simp [peColH,intH,hV',hW',sq]
  rw [hfac,Real.sqrt_sq hf0,div_le_iff₀ (by linarith : (0:ℝ)<(1-ePin p 3 z 0)^2)]
  linarith

theorem nonstar (hp : 10^14 ≤ p) (W : WeilBound (ZMod p)) (M : Finset (ZMod p))
    (hM : M.card ≤ 3) (μ : FiniteLaw (Fin 3 → ZMod p))
    (hμ : ∀ x, μ.weight x = if x ∈ triples M then ((triples M).card:ℝ)⁻¹ else 0) :
    FormBound μ (Coll.nsKer sign) (52 * (√(p:ℝ))⁻¹^2) := by
  have he : ePin p 3 M.card 0 < 1 := (small_count hp hM).2.1.trans_lt (by norm_num)
  have hsum := formBound_sum (nonstars (Coll.pairSet sign))
    (μ:=μ) (K:=fun S x y => ∏ e ∈ S, chiPair sign e x y)
    (e:=fun _ => (101/100:ℝ)*(√(p:ℝ))⁻¹^2) (fun S hS => ?_)
  · apply Blocks.FormBound.mono hsum
    have hc : (nonstars (Coll.pairSet sign)).card = 51 := by decide +kernel
    rw [sum_const,nsmul_eq_mul,hc]
    nlinarith [sq_nonneg ((√(p:ℝ))⁻¹)]
  · apply Coll.formBound_of_normalized μ (triples M) hμ
    intro f g
    obtain ⟨hs,hn⟩ := mem_nonstars.mp hS
    obtain ⟨w,hw⟩ := singleton_witness hn
    let V := witV w
    let X := witW w
    have hV : V.card=2 := witness_card_fst hw
    have hX : X.card=2 := witness_card_snd hw
    have hk := IsWitness.rectKer_opBound_acyclic hw (by omega : p≠2) sign
      (fun e he => sign_pm_of_ne_zero signs (fun e he => (mem_filter.mp (hs he)).2) e he)
      (acyclic hs hw)
    have hk' : Influence.OpBound (injTuples (ZMod p) V) (injTuples (ZMod p) X)
        (rectKer sign S V X) (1*Real.sqrt (Fintype.card (ZMod p))^2) := by
      simpa only [V,X,witV,witW,ZMod.card,one_mul] using hk
    have h := pe_class_sum_le W M (noPins p) (fun _ _ => Or.inl rfl)
      (fun _ _ h => False.elim (h rfl)) 0 (fun i => (pin_count i).le)
      (by simpa only [ZMod.card] using he) sign signs S ∅
      (fun e h => False.elim (notMem_empty e h)) V X (univ \ V) (univ \ X) hV hX
      (fun _ hi h => (mem_sdiff.mp h).2 hi) (fun _ hi h => (mem_sdiff.mp h).2 hi)
      (fun e _ => by by_cases hv : e.1∈V <;> by_cases hx : e.2∈X <;> simp [hv,hx])
      (fun e h => False.elim (notMem_empty e h)) (by norm_num) hk' f g
    simp only [classKer,prod_empty,mul_one,one_mul,filter_empty,card_empty,zero_add,
      ZMod.card,pin_count,sum_const_zero,pow_zero] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hfac := factor_price hp hM V X hV hX
    calc
      _ = (√(p:ℝ))⁻¹^2*(Real.sqrt (peFactor p 3 M.card 0 (noPins p) ∅ V X
          (univ \ V) (univ \ X))/(1-ePin p 3 M.card 0)^2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hfac (sq_nonneg _)).trans_eq (by ring)

end Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE
