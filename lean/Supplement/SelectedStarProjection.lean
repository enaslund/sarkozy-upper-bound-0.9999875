module

public import Supplement.SelectedStarFeatures
public import Sarkozy.MiddleRecords.CollisionSchur

/-! Orthogonal projection onto the first-coordinate fibres of the uniform half law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Leading

open Finset Sarkozy.PrimeGram Sarkozy.MiddleRecords Sarkozy.TraceMixing
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "H" => F → F → F → ℝ

noncomputable def hIP (f g : H) := hfSum fun s a b => f s a b*g s a b
noncomputable def hSize (f : H) := √(hIP f f)
noncomputable def lift₀ (h : F → ℝ) : H := fun s _ _ => h s
noncomputable def perp₀ (f : H) : H := fun s a b => f s a b-condExp0 f s
noncomputable def fSize (h : F → ℝ) := √(∑ s, h s^2)

theorem hSize_nn (f : H) : 0 ≤ hSize f := Real.sqrt_nonneg _

theorem hSize_sq (f : H) : hSize f^2 = hIP f f := by
  apply Real.sq_sqrt
  unfold hIP hfSum
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    ite_nonneg (mul_self_nonneg _) le_rfl

theorem hf_congr {f g : H} (h : ∀ s a b, fibre0 s a b → f s a b = g s a b) : hfSum f = hfSum g := by
  unfold hfSum
  apply sum_congr rfl; intro s _
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  split_ifs with hp
  · exact h s a b hp
  · rfl

theorem hIP_bound (f g : H) : |hIP f g| ≤ hSize f*hSize g := by
  let u (k : H) (x : F×F×F) := if fibre0 x.1 x.2.1 x.2.2 then k x.1 x.2.1 x.2.2 else 0
  have he (k l : H) : hIP k l = ∑ x,u k x*u l x := by
    rw [hIP,hfSum_eq_prod]
    apply sum_congr rfl; intro x _
    dsimp only [u]; split_ifs <;> ring
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (hSize_nn _) (hSize_nn _))).mp
  rw [sq_abs,mul_pow,hSize_sq,hSize_sq,he,he,he]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ (u f) (u g)

theorem hIP_split (f g : H) :
    hIP f g = hIP (perp₀ f) g + hIP (lift₀ (condExp0 f)) g := by
  simp only [hIP,←hfSum_add]
  apply hf_congr; intro s a b _
  unfold perp₀ lift₀
  ring

theorem lift_size (hR : ringChar F ≠ 2) (h : F → ℝ) :
    hSize (lift₀ h) = √(fibreSize F)*fSize h := by
  unfold hSize hIP lift₀ fSize
  simp only [←sq,hfSum_x0 hR,Real.sqrt_mul (fibreSize_pos hR).le]

theorem pythagoras (hR : ringChar F ≠ 2) (f : H) :
    hSize (lift₀ (condExp0 f))^2+hSize (perp₀ f)^2 = hSize f^2 := by
  rw [hSize_sq,hSize_sq,hSize_sq]
  simp only [hIP,←hfSum_add]
  have horth := hfSum_mul_x0 hR (condExp0 f) f
  have he : hfSum (fun s a b => condExp0 f s*f s a b) =
      hfSum (fun s _ _ => condExp0 f s*condExp0 f s) := by rw [horth,hfSum_x0 hR]
  have hex : hfSum (fun s a b => lift₀ (condExp0 f) s a b * lift₀ (condExp0 f) s a b +
      perp₀ f s a b * perp₀ f s a b) +
      2*hfSum (fun s a b => condExp0 f s*f s a b) =
      hfSum (fun s a b => f s a b*f s a b) + 2*hfSum (fun s _ _ => condExp0 f s*condExp0 f s) := by
    rw [←hfSum_mul_left,←hfSum_mul_left,←hfSum_add,←hfSum_add]
    apply hf_congr; intro s a b _
    unfold lift₀ perp₀
    ring
  linarith only [he,hex]

theorem cross_size (hR : ringChar F ≠ 2) (f g : H) :
    hSize (perp₀ f)*hSize (lift₀ (condExp0 g))+hSize (perp₀ g)*hSize (lift₀ (condExp0 f)) ≤
      hSize f*hSize g := by
  have hn (u : H) : 0 ≤ hSize u := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (add_nonneg (mul_nonneg (hn _) (hn _)) (mul_nonneg (hn _) (hn _)))
    (mul_nonneg (hn _) (hn _))).mp
  calc _ ≤ (hSize (lift₀ (condExp0 f))^2+hSize (perp₀ f)^2)*
        (hSize (lift₀ (condExp0 g))^2+hSize (perp₀ g)^2) := by
         nlinarith only [sq_nonneg (hSize (perp₀ f)*hSize (perp₀ g)-
           hSize (lift₀ (condExp0 f))*hSize (lift₀ (condExp0 g)))]
       _ = _ := by rw [pythagoras hR,pythagoras hR,mul_pow]

theorem lift_le (hR : ringChar F ≠ 2) (f : H) : hSize (lift₀ (condExp0 f)) ≤ hSize f := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
  exact (le_add_of_nonneg_right (sq_nonneg (hSize (perp₀ f)))).trans_eq (pythagoras hR f)

end Sarkozy.RecordInduction.VerifiedFold.Leading
