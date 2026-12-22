module

public import Supplement.SelectedMiddleUniformChamberVerified

/-! The unchanged mass-one chamber at the actual prime. Its polynomial price
is tighter than reusing one published row for every tilted interval. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PartV
open Protected.PrivatePin (Full fullLaw)
open Protected.Features.Schur

noncomputable def unchanged (p : ℕ) :=
  (5477225576/1000000000:ℝ)+4*(Real.sqrt p)⁻¹+64000*(p:ℝ)⁻¹

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem unchanged_lower (hp : 2^24≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (hn : (injLabellings (ZMod p) cut.G).Nonempty)
    (h6 : 6≤Fintype.card (ZMod p)) (f : (Half→ZMod p)→ℝ) :
    -(unchanged p*(Real.sqrt p)⁻¹)*nrm (cut.halfLaw hn) f^2 ≤
      kernelForm (cut.halfLaw hn) (cut.halfLaw hn) (BlockInputs.wKer cut hn (weight p .uniform)) f f := by
  let d := Uniform.primeRange hp
  let r := (Real.sqrt p)⁻¹
  let P := prob (fullLaw p) Avoid
  let Z := Z0 (F:=ZMod p) h6
  let ν := halfLaw (F:=ZMod p) h6
  let v := f ∘ physical
  let D := 18087936/((p:ℝ)*(p-1))
  let B := Protected.PrivatePin.privatePrice p
  let C := Protected.CorePin.corePrice p
  let g := unchanged p
  have hP : 0<P := hP_pos h6
  have hZ : 0<Z := by dsimp only [Z]; rw [←normalizer h3 hn h6]; positivity [cut.cutZ_pos hn]
  have gate := Uniform.scalar_closure_at (unchanged p) hp h3 ao h6 _ rfl
    (by unfold unchanged; rw [d.square]) (d.schur h3 w ao) d.pin_cost
  have eqP : P=(((p:ℝ)-4)*(p-5)/((p:ℝ)*(p-1))) := by dsimp only [P,fullLaw]; rw [hP_eq,ZMod.card]
  rw [←eqP] at gate
  change price p (rectPrice p)≤P*(g*r*Z-D)-B-C at gate
  have A := condLaw_lower (fullLaw p) Avoid hP constantPinKernel (c:=price p (rectPrice p))
    (lower h3 hp w ao (Real.sqrt_nonneg _) (rectangle_bound hp h3 w four)) v
  change -(price p (rectPrice p)/P)*nrm ν v^2≤kernelForm ν ν constantPinKernel v v at A
  have E : constantPinKernel=fun x y : Full p =>
      ((Ksoft x y-Protected.singles x y)+Protected.PrivatePin.totalResidual x y)+Protected.CorePin.totalResidual x y :=
    funext (fun x => funext (constantPinKernel_eq x))
  rw [E,kernelForm_add_kernel,kernelForm_add_kernel] at A
  have hB := (abs_le.mp (Protected.PrivatePin.induced_price h3 (by omega) h6 v)).2
  have hC := (abs_le.mp (Protected.CorePin.induced_price h3 (by omega) four h6 v)).2
  have hD := (abs_le.mp (Protected.overlap_form (JointRows.PaleyGauss.chi_neg_one h3) h6 v v)).1
  rw [ZMod.card] at hD
  change _≤B/P*nrm ν v^2 at hB
  change _≤C/P*nrm ν v^2 at hC
  change -(D*nrm ν v*nrm ν v)≤_ at hD
  have budget : price p (rectPrice p)/P+B/P+C/P+D≤g*r*Z := by
    rw [←add_div,←add_div,←le_sub_iff_add_le,div_le_iff₀ hP]
    linarith only [gate]
  have T := mul_le_mul_of_nonneg_right budget (sq_nonneg (nrm ν v))
  rw [uniform_form h3 hn h6,norm hn h6]
  change -(g*r)*nrm ν v^2 ≤ kernelForm ν ν (fun x y => K0 x y/Z) v v
  have hK : K0 (F:=ZMod p)=fun x y => (Ksoft x y-Protected.singles x y)+(Protected.singles x y-collK x y) := by
    funext x y; rw [K0_eq]; ring
  rw [kernelForm_div_kernel,le_div_iff₀ hZ,hK,kernelForm_add_kernel]
  linarith only [T,A,hB,hC,hD]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted
