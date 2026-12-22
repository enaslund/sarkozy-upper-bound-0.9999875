module

public import Supplement.SelectedMiddleCoherentProductProjection
public import Sarkozy.PositiveRoots.CoherentElementaryNorms

/-! A raw star with a fixed marked coordinate has a free Paley transform
whenever a second marked coordinate survives. The cube estimate transfers
to the physical core with its established density bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Sarkozy.SpectralC.TwoLabel Sarkozy.SpectralD Sarkozy.PositiveRoots.CoherentFrame
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]

noncomputable def evalStar (S : Finset ι) (i : ι) (F : ZMod p×ZMod p→ℝ) (x : ι→ZMod p) :=
  (fieldLaw p).expect (fun z => StarMatrix.psi S z x*F (z,x i))

theorem evalStar_cube (hp2 : p≠2) (S : Finset ι) (i j : ι) (hj : j∈S) (hji : j≠i) (F : ZMod p×ZMod p→ℝ) :
    (cube p ι).expect (fun x => evalStar S i F x^2) ≤ (p:ℝ)⁻¹*nrm ((fieldLaw p).product (fieldLaw p)) F^2 := by
  let π := fieldLaw p
  apply JointRows.Star.expect_two_coordinate_bound (fun _ : ι => π) i j
  intro x
  let T := fun a z => StarMatrix.psi (S.erase j) z (Function.update x i a)
  have eq (a b : ZMod p) : evalStar S i F (Function.update (Function.update x i a) j b)=characterMap (fun z => T a z*F (z,a)) b := by
    apply π.expect_congr; intro z
    have e : StarMatrix.psi S z (Function.update (Function.update x i a) j b)=Sarkozy.SpectralC.chiRe (z-b)*T a z := by
      unfold StarMatrix.psi T
      rw [←mul_prod_erase S _ hj,Function.update_self]
      congr 1; apply prod_congr rfl; intro k hk
      rw [Function.update_of_ne (ne_of_mem_erase hk)]
    simp only [e,Function.update_of_ne hji.symm,Function.update_self,mul_assoc]
  simp only [eq]
  rw [nrm_sq_expect,FiniteLaw.expect_product,expect_comm (fieldLaw p) (fieldLaw p) (fun z a => F (z,a)^2),←FiniteLaw.expect_const_mul]
  apply π.expect_mono; intro a
  apply (characterMap_sq hp2 _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply π.expect_mono; intro z
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (abs_prod_chiRe_le (S.erase j) (Function.update x i a) z))

theorem evalStar_core (hp : 2^45≤p) (h3 : p%4=3) [Nonempty (CoreT (ZMod p))]
    (S : Finset (Fin 4)) (i j : Fin 4) (hj : j∈S) (hji : j≠i) (F : ZMod p×ZMod p→ℝ) :
    nrm coreLaw (fun C : CoreT (ZMod p) => evalStar S i F C.val) ≤
      ((41/10)*rad p)*nrm ((fieldLaw p).product (fieldLaw p)) F := by
  apply nrm_le_of_sq_le _ _ (by positivity [rad_pos (p:=p)])
  rw [nrm_sq_expect]
  apply (coreLaw_cube_comparison h3 (by omega) (fun x => evalStar S i F x^2) (fun _ => sq_nonneg _)).trans
  have d := core_density_small_40 (p:=p) (by omega)
  have h := mul_le_mul_of_nonneg_left (evalStar_cube (by omega) S i j hj hji F) (coreCubeDensity_pos (by omega : 7<p)).le
  apply h.trans; rw [rad_sq,mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [d]

theorem evalStar_pair (hp : 2^45≤p) [Nonempty (PairT (ZMod p))] (S : Finset (Fin 2))
    (i j : Fin 2) (hj : j∈S) (hji : j≠i) (F : ZMod p×ZMod p→ℝ) :
    nrm pairLaw (fun b : PairT (ZMod p) => evalStar S i F ![b.val.1,b.val.2]) ≤
      ((1001/1000)*rad p)*nrm ((fieldLaw p).product (fieldLaw p)) F := by
  apply nrm_le_of_sq_le _ _ (by positivity [rad_pos (p:=p)])
  rw [nrm_sq_expect]
  apply (pairLaw_le_privateCube (fun x => evalStar S i F x^2) (fun _ => sq_nonneg _)).trans
  have n : (2^45:ℝ) ≤ p := by exact_mod_cast hp
  have d : (p:ℝ)/(p-1) ≤ (1001/1000)^2 := by rw [div_le_iff₀ (show 0<(p:ℝ)-1 by linarith)]; linarith only [n]
  have h := mul_le_mul_of_nonneg_left (evalStar_cube (by omega) S i j hj hji F)
    (show 0≤(p:ℝ)/(p-1) from div_nonneg (Nat.cast_nonneg p) (by linarith only [n]))
  apply h.trans; rw [rad_sq,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d (sq_nonneg _)) (sq_nonneg _)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
