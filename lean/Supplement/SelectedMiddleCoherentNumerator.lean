module

public import Supplement.SelectedMiddleCoherentErrors
public import Supplement.SelectedMiddleL20TiltPositiveForms

/-! The unnormalized coherent two-layer chamber form, its scalar mass,
and its full two-sided remainder after removing the old and linear terms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame
variable {p : ℕ} [Fact p.Prime]

noncomputable def num (x y : Full p) := K0 x y*W x y
noncomputable def remainderK (x y : Full p) := t^2*covK x y+mainMass*collK x y+(-1)*weightedColl x y

theorem numerator_eq (x y : Full p) : num x y=mainMass*K0 x y+(2*t)*linearK x y+remainderK x y := by
  unfold num W remainderK weightedColl W covK linearK mainMass
  rw [K0_eq]; ring

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
noncomputable def M (h6 : 6 ≤ Fintype.card (ZMod p)) :=
  kernelForm (halfLaw h6) (halfLaw h6) (num (p:=p)) (fun _ => 1) (fun _ => 1)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem numerator_form (μ : FiniteLaw (Full p)) (f g : Full p→ℝ) :
    kernelForm μ μ num f g=mainMass*kernelForm μ μ K0 f g+(2*t)*kernelForm μ μ linearK f g+kernelForm μ μ remainderK f g := by
  have e : (num (p:=p))=fun x y => mainMass*K0 x y+(2*t)*linearK x y+1*remainderK x y := by
    funext x y; rw [one_mul,numerator_eq]
  rw [e,kernelForm_lin3,one_mul]

theorem remainder (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f g : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) remainderK f g| ≤ (140000*(p:ℝ)⁻¹)*nrm (halfLaw h6) f*nrm (halfLaw h6) g := by
  let μ := halfLaw (F:=ZMod p) h6
  unfold remainderK
  rw [kernelForm_lin3]
  apply ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
  simp only [abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_nonneg (show 0 ≤ mainMass by norm_num [mainMass,eta,t,sigma]),abs_neg,abs_one,one_mul]
  have A := mul_le_mul_of_nonneg_left (covariance hp h3 w four h6 f g) (sq_nonneg t)
  have B := mul_le_mul_of_nonneg_left (plain_coll_bound hp h3 w h6 f g) (show 0 ≤ mainMass by norm_num [mainMass,eta,t,sigma])
  have C := weighted_coll_bound hp h3 w h6 f g
  have n : 0 ≤ (p:ℝ)⁻¹*nrm μ f*nrm μ g := by positivity [nrm_nonneg μ f,nrm_nonneg μ g]
  apply (add_le_add (add_le_add A B) C).trans
  change _ ≤ _*nrm μ f*nrm μ g
  dsimp only [μ] at n
  norm_num [mainMass,t,sigma,eta] at *
  linarith only [n]

theorem old_mass (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (ao : Target.AhlgrenOno)
    (h6 : 6 ≤ Fintype.card (ZMod p)) : 999/1000 ≤ Z0 (F:=ZMod p) h6 ∧ Z0 (F:=ZMod p) h6 ≤ 11/10 := by
  let μ := halfLaw (F:=ZMod p) h6
  have r0 : 0<rad p := rad_pos
  have rs := rad_small hp
  have Q : rad p^2 ≤ rad p := by nlinarith only [mul_nonneg r0.le (show 0 ≤ 1-rad p by linarith only [rs])]
  have L := uniform_floor (show 2^24 ≤ p by omega) h3 ao h6
  rw [div_eq_mul_inv,rad_sq] at L
  refine ⟨by linarith only [L,rs,Q],?_⟩
  have le : Z0 (F:=ZMod p) h6 ≤ kernelForm μ μ Ksoft (fun _ => 1) (fun _ => 1) := by
    simp only [Z0,kernelForm_apply,mul_one,one_mul]
    apply μ.expect_mono; intro x; apply μ.expect_mono; intro y
    rw [K0_eq]; exact sub_le_self _ (collK_nonneg (JointRows.PaleyGauss.chi_neg_one h3) x y)
  have B := Ksoft_actual_bound w h3 (by omega : 6 ≤ p) (fun _ => 1)
  rw [nrm_one,one_pow,mul_one] at B
  have h7 : (7:ℝ)<p := by exact_mod_cast (show 7<p by omega)
  have CP : 0 ≤ privateCompression p := by
    rw [privateCompression_eq (by omega : 6 ≤ p)]
    exact div_nonneg (by norm_num) (mul_nonneg (by rw [sub_nonneg,div_le_one (by linarith)]; linarith)
      (by rw [sub_nonneg,div_le_one (by linarith)]; linarith))
  have est := mul_le_mul (pow_le_pow_left₀ (rectangleMassUpper_nonneg (p:=p)) (rectangleMassUpper_small_40 (by omega : 2^40 ≤ p)) 2)
    (privateCompression_le (by omega : 4096 ≤ p)) CP (by positivity)
  exact le.trans ((le_abs_self _).trans (B.trans (est.trans (by norm_num))))

theorem mass_lower (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (h6 : 6 ≤ Fintype.card (ZMod p)) : 148/100 ≤ M (p:=p) h6 := by
  let μ := halfLaw (F:=ZMod p) h6
  let one : Full p→ℝ := fun _ => 1
  have A := (old_mass hp h3 w ao h6).1
  have B := physical_one hp h3 w h6 one
  have C := remainder hp h3 w four h6 one one
  simp only [one,nrm_one,mul_one,rad_sq] at B C
  change 148/100 ≤ kernelForm μ μ num one one
  rw [numerator_form]
  change _ ≤ mainMass*Z0 h6+(2*t)*kernelForm μ μ linearK one one+kernelForm μ μ remainderK one one
  have r0 : 0<rad p := rad_pos
  have rs := rad_small hp
  have Q : rad p^2 ≤ rad p/5000000 := by nlinarith only [mul_le_mul_of_nonneg_left rs r0.le]
  have b : -(10*rad p) ≤ kernelForm μ μ linearK one one := (abs_le.mp B).1
  have c : -(140000*rad p^2) ≤ kernelForm μ μ remainderK one one := (abs_le.mp C).1
  norm_num [mainMass,eta,t,sigma]
  linarith only [A,b,c,rs,Q]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
