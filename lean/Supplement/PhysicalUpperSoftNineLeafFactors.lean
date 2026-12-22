module

public import Supplement.PhysicalUpperSoftNineCollisionPrice

/-! Uniform factors multiplying the two-witness exposures in a grouped
soft nonstar certificate. All unselected coordinates can be frozen. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings
open scoped BigOperators

private theorem factor_small {p : ℕ} (hp : 2^47≤p) {s : ℕ} (hs : s≤10) :
    denseLeafFactor p (1/1000000) 18 9 6 s ≤ 1001/1000 := by
  have h := UpperPrime.FE.rate (show 2^46≤p by omega)
  have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) h 2
  have err := (coarseError_mono (q:=(p:ℝ)) (by norm_num : (0:ℝ)≤18) hs)
  rw [coarseError_eq 10] at err
  have hp2 : (2:ℝ)^s≤1024 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hs).trans (by norm_num)
  have ht := mul_le_mul h2 hp2 (show 0 ≤ (2:ℝ)^s by positivity) (sq_nonneg _)
  unfold denseLeafFactor
  apply (div_le_iff₀ (by norm_num)).mpr
  norm_num at err h2 h ht ⊢
  linarith

private theorem dim_le (k : Fin 3) (σ : I → I → ℤ) (H : Finset (I × I)) (C : Finset I) (ord : I → ℕ)
    (inc : H⊆collisionCross σ) (deg : ∀ i, degree k i+collisionR σ i≤7) (b : I) :
    coverRowS (halfGraph k) C ord H b≤10 := by
  have h := coverRow_nbrCount_le (halfGraph k) (coverRowEarlier C ord b) b
  have sub : coverRowH H b ⊆ rowsN σ b := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (inc (mem_filter.mp hj).2)).2⟩
  exact ((Nat.add_le_add h (card_le_card sub)).trans (deg b)).trans (by decide)

private theorem product_le {p : ℕ} (hp : 2^47≤p) (k : Fin 3) (σ : I → I → ℤ) (H : Finset (I × I)) (C : Finset I) (ord : I → ℕ)
    (inc : H⊆collisionCross σ) (deg : ∀ i, degree k i+collisionR σ i≤7) :
    (∏ i ∈ C, denseLeafFactor p (1/1000000) 18 9 6 (coverRowS (halfGraph k) C ord H i)) ≤ (1001/1000:ℝ)^9 := by
  have small (i : I) := factor_small hp (dim_le k σ H C ord inc deg i)
  calc _ ≤ ∏ _i ∈ C,(1001/1000:ℝ) := by
         apply prod_le_prod₀ (fun i _ => by
           unfold denseLeafFactor
           apply div_nonneg _ (by norm_num)
           have h := coarseError_nonneg (q:=(p:ℝ)) (by norm_num : (0:ℝ)≤18) (coverRowS (halfGraph k) C ord H i)
           positivity) (fun i _ => small i)
       _ ≤ _ := by
         rw [prod_const]
         exact pow_le_pow_right₀ (by norm_num) (show C.card≤9 from (card_le_univ _).trans (by simp [I]))

theorem square_root_factors {p : ℕ} (hp : 2^47≤p) (k : Fin 3) (D : Coeff) {a : ℕ} (geo : collGeometry k D a)
    (Fr : Finset (I × I)) (hFr : Fr⊆occupied D) (V W : Finset I) (ordX ordZ : I → ℕ) :
    Real.sqrt (denseLeafProd (halfGraph k) p (1/1000000) 9 3 Fr V W (univ \ V) (univ \ W) ordX ordZ) ≤ (1001/1000:ℝ)^9 := by
  let σ := incidence D
  have hc : ∀ e ∈ Fr, σ e.1 e.2≠0 := by
    intro e he
    have hd := (mem_filter.mp (hFr he)).2
    simp [σ,incidence,hd]
  have hz : Fr.filter (fun e => e.2∈univ \ W) ⊆ collisionCross σ := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,hc e (mem_filter.mp he).1⟩
  have hx : (Fr.image Prod.swap).filter (fun e => e.2∈univ \ V) ⊆ collisionCross (skT σ) := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_filter.mp he).1
    simpa only [collisionCross,mem_filter,mem_univ,true_and,skT,Prod.fst_swap,Prod.snd_swap,neg_ne_zero] using hc v hv
  have L := product_le hp k σ _ (univ \ W) ordZ hz (geo.2 false).1
  have R := product_le hp k (skT σ) _ (univ \ V) ordX hx (geo.2 true).1
  have pos (s : ℕ) : 0≤denseLeafFactor p (1/1000000) 18 9 6 s := by
    unfold denseLeafFactor
    have h := coarseError_nonneg (q:=(p:ℝ)) (by norm_num : (0:ℝ)≤18) s
    positivity
  have e (S : Finset I) : univ \ (S ∪ (univ \ S))=∅ := by ext; simp
  unfold denseLeafProd
  simp only [e,prod_empty,one_mul,mul_one]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [pow_two]
  exact mul_le_mul L R (prod_nonneg fun _ _ => pos _) (by positivity)

theorem row_ratio {p : ℕ} (hp : 2^47≤p) (k : Fin 3) :
    rowsR (halfGraph k) p 9 univ ≤ (1000001/999999:ℝ)^9 := by
  calc _ ≤ ∏ _i : I,(1000001/999999:ℝ) := by
          apply prod_le_prod₀
          · intro i _
            have h := half_error hp k i
            have h0 := coarseError_nonneg (q:=(p:ℝ)) (by norm_num : (0:ℝ)≤9) (degree k i)
            change 0≤(1+coarseError (degree k i) p 9)/(1-coarseError (degree k i) p 9)
            exact div_nonneg (by linarith) (by linarith)
          · intro i _
            have h := half_error hp k i
            change (1+coarseError (degree k i) p 9)/(1-coarseError (degree k i) p 9)≤_
            apply (div_le_iff₀ (by linarith)).mpr
            linarith
       _ = _ := by simp [div_pow]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
