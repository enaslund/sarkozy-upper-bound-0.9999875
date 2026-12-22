module

public import Supplement.PhysicalUpperLineDenseLowCollision
public import Sarkozy.ExtractionK.TwoSided

/-! Uniform extraction factors on a dense 18-site support with at most five
incident cross pairs per side. They apply to arbitrary witness covers and orders. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.Extraction Sarkozy.ExtractionK
abbrev Edge := I × I
def Shape (M : Finset Edge) : Prop := ∀ i, (intH M i).card≤5 ∧ (coverRowH M i).card≤5
instance (M : Finset Edge) : Decidable (Shape M) := by unfold Shape; infer_instance

private theorem factor {p : ℕ} (hp : 2^47≤p) {u t d : ℕ} (ht : t≤9) (hu : u≤36) (hd : d≤8) :
    denseLeafFactor p (1/300000) u 18 d t ≤ 1001/1000 := by
  have r := UpperPrime.FE.rate (show 2^46≤p by omega)
  have r2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) r 2
  have c := coarseError_mono (q:=(p:ℝ)) (show 0≤(u:ℝ) by positivity) ht
  rw [coarseError_eq 9] at c
  have uR : (u:ℝ)≤36 := by exact_mod_cast hu
  have rt : (2:ℝ)^t≤512 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ht).trans (by norm_num)
  have rd : (2:ℝ)^d≤256 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hd).trans (by norm_num)
  unfold denseLeafFactor
  apply (div_le_iff₀ (by norm_num)).mpr
  have x := mul_le_mul (mul_le_mul r2 rt (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left rd (by norm_num : (0:ℝ)≤18)) (by positivity) (by positivity)
  have n := mul_le_mul (mul_le_mul_of_nonneg_left uR (by norm_num : (0:ℝ)≤512)) r2 (sq_nonneg _) (by norm_num)
  norm_num at c x r r2 n ⊢
  linarith

theorem shape_sub {M Fr : Finset Edge} (h : Shape M) (sub : Fr⊆M) : Shape Fr := by
  intro i
  have a : intH Fr i⊆intH M i := fun _ hx=> mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hx).2⟩
  have b : coverRowH Fr i⊆coverRowH M i := fun _ hx=> mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hx).2⟩
  exact ⟨(card_le_card a).trans (h i).1,(card_le_card b).trans (h i).2⟩

private theorem shape_swap {M : Finset Edge} (h : Shape M) : Shape (M.image Prod.swap) := by
  intro i
  have eq (u v : I) : (u,v)∈M.image Prod.swap ↔ (v,u)∈M := by
    constructor
    · intro hx
      obtain ⟨⟨a,b⟩,hab,hh⟩ := mem_image.mp hx
      change (b,a)=(u,v) at hh
      cases hh
      exact hab
    · intro hx
      exact mem_image.mpr ⟨(v,u),hx,rfl⟩
  simpa only [intH,coverRowH,eq] using And.intro (h i).2 (h i).1

private theorem weighted_product {p : ℕ} (hp : 2^47≤p) (S : Finset I) (t : I → ℕ)
    (ht : ∀ i,t i≤9) {u d : ℕ} (hu : u≤36) (hd : d≤8) :
    (∏ i∈S,denseLeafFactor p (1/300000) u 18 d (t i))≤(1001/1000:ℝ)^18 := by
  calc _ ≤ ∏ _i∈S,(1001/1000:ℝ) := by
            apply prod_le_prod₀ _ (fun i _ => factor hp (ht i) hu hd)
            intro i _
            unfold denseLeafFactor
            have c := coarseError_nonneg (q:=(p:ℝ)) (show 0≤(u:ℝ) by positivity) (t i)
            positivity
       _ ≤ _ := by
            rw [prod_const]
            exact pow_le_pow_right₀ (by norm_num) ((card_le_univ S).trans (by simp [I]))

theorem sqrt_factors {p : ℕ} (hp : 2^47≤p) (s : Bool) (Fr : Finset Edge) (str : Shape Fr)
    (V W Cx Cz : Finset I) (ox oz : I → ℕ) :
    Real.sqrt (denseLeafProd (halfGraph s) p (1/300000) 18 4 Fr V W Cx Cz ox oz) ≤ (1001/1000:ℝ)^36 := by
  let H := halfGraph s
  have integrated (M : Finset Edge) (hM : Shape M) (o : I→ℕ) (i : I) : intS H o M i≤9 :=
    Nat.add_le_add ((ordT_le_deg H o i).trans (degree_le s i)) (hM i).1
  have covered (M : Finset Edge) (hM : Shape M) (C : Finset I) (o : I→ℕ) (i : I) :
      coverRowS H C o (M.filter (fun e=>e.2∈C)) i≤9 :=
    Nat.add_le_add ((coverRow_nbrCount_le H (coverRowEarlier C o i) i).trans (degree_le s i))
      ((shape_sub hM (filter_subset ..) i).2)
  have hx := weighted_product hp (univ \ (V∪Cx)) _ (integrated Fr str ox) (by decide : 18≤36) (by decide : 4≤8)
  have hz := weighted_product hp Cz _ (covered Fr str Cz oz) (by decide : 36≤36) (by decide : 8≤8)
  have hy := weighted_product hp (univ \ (W∪Cz)) _ (integrated _ (shape_swap str) oz) (by decide : 18≤36) (by decide : 4≤8)
  have hw := weighted_product hp Cx _ (covered _ (shape_swap str) Cx ox) (by decide : 36≤36) (by decide : 8≤8)
  have pos (u d t : ℕ) : 0≤denseLeafFactor p (1/300000) u 18 d t := by
    unfold denseLeafFactor
    have h := coarseError_nonneg (q:=(p:ℝ)) (show 0≤(u:ℝ) by positivity) t
    positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  unfold denseLeafProd
  have h := mul_le_mul (mul_le_mul (mul_le_mul hx hz (prod_nonneg fun _ _ => pos ..) (by positivity))
    hy (prod_nonneg fun _ _ => pos ..) (by positivity)) hw (prod_nonneg fun _ _ => pos ..) (by positivity)
  exact h.trans_eq (by ring)

theorem row_ratio {p : ℕ} (hp : 2^47≤p) (k : Bool) :
    rowsR (halfGraph k) p 18 univ ≤ (300001/299999:ℝ)^18 := by
  calc _ ≤ ∏ _i : I,(300001/299999:ℝ) := by
          apply prod_le_prod₀
          · intro i _
            have h := half_error hp k i
            have h0 := coarseError_nonneg (q:=(p:ℝ)) (by norm_num : (0:ℝ)≤18) (degree k i)
            change 0≤(1+coarseError (degree k i) p 18)/(1-coarseError (degree k i) p 18)
            exact div_nonneg (by linarith) (by linarith)
          · intro i _
            have h := half_error hp k i
            change (1+coarseError (degree k i) p 18)/(1-coarseError (degree k i) p 18)≤_
            apply (div_le_iff₀ (by linarith)).mpr
            linarith
       _ = _ := by simp [div_pow]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
