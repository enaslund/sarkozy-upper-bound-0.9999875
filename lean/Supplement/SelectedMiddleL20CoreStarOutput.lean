module

public import Supplement.SelectedMiddleL20CoreStarTransforms
public import Sarkozy.JointRows.StarContract

/-! Orthogonality of the eight output supports in the core-pin star
operator. The empty support is retained explicitly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin.Stars
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame
open Sarkozy.JointRows

abbrev Higher := {S : Finset (Fin 3) // 2≤S.card}
abbrev Slot := Unit⊕(Fin 3⊕Higher)
def support : Slot→Finset (Fin 3) := Sum.elim (fun _ => ∅) (Sum.elim (fun k => {k}) Subtype.val)

theorem higher_size : Fintype.card Higher=4 := by decide +kernel
theorem support_injective : Function.Injective support := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

private theorem exact_raw (h3 : p%4=3) (S : Finset (Fin 3)) (h : ZMod p→ℝ) :
    Star.ExactSupport (fun _ : Fin 3 => fieldLaw p) S (rawStarMap S h) := by
  have e : StarOps.wOp (fun _ : Fin 3 => fieldLaw p) S h=rawStarMap S h := by
    funext x
    unfold StarOps.wOp rawStarMap Sarkozy.SpectralD.StarMatrix.psi fieldLaw
    simp_rw [uniform_phi h3]
    exact FiniteLaw.expect_congr _ (fun _ => mul_comm _ _)
  rw [←e]; exact StarOps.wOp_exactSupport _ _ _

/-- Pythagoras for the constant, three centred singleton outputs, and
four higher-order signed raw star ranges. -/
theorem output_energy (h3 : p%4=3) (c : ℝ) (A : Fin 3→ZMod p→ℝ)
    (hA : ∀ k,(fieldLaw p).expect (A k)=0) (s : Higher→ℝ) (H : ZMod p→ℝ) :
    nrm (cube p (Fin 3)) (fun x => c+(∑ k,A k (x k))+∑ S : Higher,s S*rawStarMap S.val H x)^2=
      c^2+(∑ k,nrm (fieldLaw p) (A k)^2)+∑ S : Higher,nrm (cube p (Fin 3)) (fun x => s S*rawStarMap S.val H x)^2 := by
  let ν := cube p (Fin 3)
  let T : Slot→(Fin 3→ZMod p)→ℝ := Sum.elim (fun _ _ => c)
    (Sum.elim (fun k x => A k (x k)) (fun S x => s S*rawStarMap S.val H x))
  have ex (k : Slot) : Star.ExactSupport (fun _ : Fin 3 => fieldLaw p) (support k) (T k) := by
    rcases k with _|k
    · exact ⟨fun _ _ _ => rfl,fun _ he => False.elim (notMem_empty _ he)⟩
    rcases k with k|S
    · have hE := StarOps.uOp_exactSupport (fun _ : Fin 3 => fieldLaw p) k (A k)
      have hF : StarOps.uOp (fun _ : Fin 3 => fieldLaw p) k (A k)=fun x => A k (x k) := by
        funext x; simp only [StarOps.uOp,hA,sub_zero]
      rw [hF] at hE; exact hE
    · exact StarOps.exactSupport_const_mul _ (exact_raw h3 S.val H) (s S)
  have hy (x : Fin 3→ZMod p) : c+(∑ k,A k (x k))+∑ S : Higher,s S*rawStarMap S.val H x=∑ k,T k x := by
    simp [T,Fintype.sum_sum_type,add_assoc]
  have hsq : nrm ν (fun x => ∑ k,T k x)^2=∑ k,nrm ν (T k)^2 := by
    rw [nrm_sq_eq]
    change FiveType.ip ν (fun x => ∑ k,T k x) (fun x => ∑ k,T k x)=_
    rw [StarOps.ip_sum_sum ν univ T univ T,StarOps.sum_sum_diag univ (fun i j => FiveType.ip ν (T i) (T j)) (fun i _ j _ hij =>
      Star.hoeffding_orthogonal _ (fun he => hij (support_injective he)) (ex i) (ex j))]
    apply sum_congr rfl; intro k _
    exact (nrm_sq_eq _ _).symm
  have hsingle (k : Fin 3) : nrm ν (fun x => A k (x k))^2=nrm (fieldLaw p) (A k)^2 := by
    rw [nrm_sq_expect,nrm_sq_expect]
    exact StarOps.expect_eval (fun _ : Fin 3 => fieldLaw p) k (fun z => A k z^2)
  simp_rw [hy]
  rw [hsq,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [T,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,hsingle]
  rw [nrm_sq_expect,FiniteLaw.expect_const]; ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin.Stars
