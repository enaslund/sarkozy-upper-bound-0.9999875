module

public import Supplement.SelectedUpperRootHistoricalLowGeometry

/-! Rational upper count factors for the 36-site ordered collision operator. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered.Low

open Finset Sarkozy.SpectralC Sarkozy.Extraction Sarkozy.SpectralD Sarkozy.Labellings

def err (q : ℚ) (t n : ℕ) : ℚ :=
  2^t*(((t:ℚ)/2-1+(2:ℚ)⁻¹^t)*q+n*q^2)
def den (q : ℚ) : ℚ := (1-err q 10 36)^36
def profileProduct (c : Cut) (q : ℚ) (s : ℕ) : ℚ :=
  ∏ i : Fin 36,(1+err q (min 20 (profileAt c i+s)) 72)
def fullProduct (q : ℚ) : ℚ := (1+err q 20 72)^36

def coeff (c : Cut) (q : ℚ) : ℚ :=
  ((Signed.signedMass c)*profileProduct c q 0 +
      profileProduct c q 1*1920000000^2*q^2 +
      2*fullProduct q*1920000000^3*q^4)/den q

variable (c : Cut) {p : ℕ} (q : ℚ) (hq : rp p ≤ (q:ℝ))

include hq in
theorem err_bound (t n : ℕ) : coarseError t (p:ℝ) n ≤ (err q t n:ℝ) := by
  have hg := collision_coarseH_nonneg t
  unfold err
  push_cast
  change 2^t*(coarseH t*rp p+(n:ℝ)*(rp p)^2) ≤ 2^t*(coarseH t*(q:ℝ)+(n:ℝ)*(q:ℝ)^2)
  have hr : 0≤rp p := by unfold rp; positivity
  gcongr

include hq in
theorem error_nonneg (t n : ℕ) : 0 ≤ (err q t n:ℝ) :=
  (coarseError_nonneg (q:=(p:ℝ)) (Nat.cast_nonneg n) t).trans (err_bound q hq t n)

include hq in
theorem product_nonneg (s : ℕ) : 0 ≤ (profileProduct c q s:ℝ) := by
  unfold profileProduct
  push_cast
  exact prod_nonneg fun _ _ => add_nonneg zero_le_one (error_nonneg q hq _ _)

theorem full_nonneg : 0 ≤ (fullProduct q:ℝ) := by
  unfold fullProduct
  push_cast
  positivity

private theorem factor_nonneg (x : ℕ) : 0 ≤ 1+coarseError x (p:ℝ) 72 :=
  add_nonneg zero_le_one (coarseError_nonneg (by norm_num) _)

include hq in
theorem profile_product_bound (s : ℕ) (t : Site c → ℕ) (S : Finset (Site c))
    (h : ∀ v ∈ S,t v ≤ min 20 (profileAt c ((chart c).symm v)+s)) :
    ∏ v ∈ S,(1 + coarseError (t v) (p:ℝ) 72) ≤ (profileProduct c q s:ℝ) := by
  let f (v : Site c) := 1+(err q (min 20 (profileAt c ((chart c).symm v)+s)) 72:ℝ)
  have h1 (v : Site c) : 1 ≤ f v := le_add_of_nonneg_right (error_nonneg q hq _ _)
  calc _ ≤ ∏ v ∈ S,f v := prod_le_prod₀ (fun v _ => factor_nonneg (p:=p) (t v)) fun v hv =>
          add_le_add_right ((coarseError_mono (by norm_num) (h v hv)).trans (err_bound q hq _ 72)) 1
       _ ≤ ∏ v,f v := prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun v _ => zero_le_one.trans (h1 v)) (fun v _ _ => h1 v)
       _ = _ := by
          rw [←(chart c).prod_comp f]
          unfold profileProduct
          push_cast
          simp only [f,Equiv.symm_apply_apply]

include hq in
theorem two_upper : collisionUpsK (physical c).halfGraph (physical c).sgn (fun _ => rank c) p 36 2 ≤
    (profileProduct c q 1:ℝ) := by
  unfold collisionUpsK
  norm_num only [Nat.cast_ofNat,show 2*(36:ℝ)=72 by norm_num]
  exact profile_product_bound c q hq 1 _ univ (fun v _ => two_pin c v)

include hq in
theorem all_upper (k : ℕ) : collisionUpsK (physical c).halfGraph (physical c).sgn (fun _ => rank c) p 36 k ≤
    (fullProduct q:ℝ) := by
  unfold collisionUpsK fullProduct
  push_cast
  calc _ ≤ ∏ _v : Site c,(1+(err q 20 72:ℝ)) := by
          apply prod_le_prod₀
          · intro v _
            exact add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)
          · intro v _
            have ht : collisionTk (physical c).halfGraph (physical c).sgn (fun _ => rank c) k v ≤ 20 := by
              exact (min_le_left _ _).trans ((Nat.add_comm ..).le.trans (degree20 c v))
            have he := (coarseError_mono (by norm_num : (0:ℝ)≤72) ht).trans (err_bound q hq 20 72)
            norm_num only [Nat.cast_ofNat,show 2*(36:ℝ)=72 by norm_num]
            exact add_le_add_right he 1
       _ = _ := by rw [prod_const,card_univ,nsites]

include hq in
theorem lint (hd : err q 10 36 < 1) :
    0 < (den q:ℝ) ∧ (den q:ℝ) ≤ collisionLint (physical c).halfGraph p 36 := by
  have h1 := (Rat.cast_lt (K:=ℝ)).mpr hd
  push_cast at h1
  unfold den
  push_cast
  refine ⟨pow_pos (sub_pos.mpr h1) _,?_⟩
  calc _ = ∏ _v : Site c,(1-(err q 10 36:ℝ)) := by rw [prod_const,card_univ,nsites]
       _ ≤ _ := prod_le_prod₀ (fun _ _ => sub_nonneg.mpr h1.le) fun v _ => by
         have he := (coarseError_mono (by norm_num : (0:ℝ)≤36) (internal_degree c v)).trans (err_bound q hq 10 36)
         exact sub_le_sub_left he 1

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered.Low
