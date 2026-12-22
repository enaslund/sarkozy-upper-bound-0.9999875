module

public import Supplement.SelectedMiddleCoherentNegativeForms

/-! Uniform scalar normalization of the selected terminal chamber's
negative order. The available joint allowance for the signed linear
interaction and the injectivity deletion is 76900/p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PositiveRoots.CoherentFrame Sarkozy.PartV
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev finalPrice : ℝ := 543445/100000
noncomputable def centerPrice (r : ℝ) := (finalPrice-841*r)*r

omit [Fact p.Prime] in
theorem rad_45 (hp : 2^45≤p) : rad p ≤ 1/5931641 := by
  have h : (5931641:ℝ) ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    (by exact_mod_cast (show 5931641^2≤p by omega))
  exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)

private theorem center_nonnegative {r : ℝ} (r0 : 0≤r) (rs : r≤1/5931641) : 0≤centerPrice r := by
  apply mul_nonneg _ r0
  norm_num [finalPrice]; linarith only [rs]

private theorem gate {r m : ℝ} (r0 : 0≤r) (rs : r≤1/5931641) (hm : mainMass-34*r ≤ m) :
    mainMass*(r*leadingPrice*(1+434*r))+(680*mainMass+t^2*26401+76900)*r^2 ≤ centerPrice r*m := by
  apply LE.le.trans _ (mul_le_mul_of_nonneg_left hm (center_nonnegative r0 rs))
  have a : mainMass*leadingPrice+(434*mainMass*leadingPrice+680*mainMass+t^2*26401+76900+34*finalPrice+841*mainMass)*r ≤ mainMass*finalPrice := by
    norm_num [mainMass,eta,t,sigma,leadingPrice,finalPrice]
    linarith only [rs]
  unfold centerPrice
  nlinarith only [mul_le_mul_of_nonneg_right a r0,mul_nonneg (sq_nonneg r) r0]

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem mass_refined (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (h6 : 6 ≤ Fintype.card (ZMod p)) : mainMass-34*rad p ≤ M (p:=p) h6 := by
  let μ := halfLaw (F:=ZMod p) h6
  let one : Full p→ℝ := fun _ => 1
  have A := uniform_floor (show 2^24 ≤ p by omega) h3 ao h6
  rw [div_eq_mul_inv,rad_sq] at A
  have B := physical_one hp h3 w h6 one
  have C := remainder hp h3 w four h6 one one
  simp only [one,nrm_one,mul_one,rad_sq] at B C
  change _ ≤ kernelForm μ μ num one one
  rw [numerator_form]
  change _ ≤ mainMass*Z0 h6+(2*t)*kernelForm μ μ linearK one one+kernelForm μ μ remainderK one one
  have b : -(10*rad p) ≤ kernelForm μ μ linearK one one := (abs_le.mp B).1
  have c : -(140000*rad p^2) ≤ kernelForm μ μ remainderK one one := (abs_le.mp C).1
  have Q := mul_le_mul_of_nonneg_right (rad_small hp) (rad_pos (p:=p)).le
  norm_num [mainMass,eta,t,sigma]
  nlinarith only [A,b,c,Q,(rad_pos (p:=p)).le]

/-- The centered interaction with the accepting kernel, including the
weighted deletion, on both copies of the paper's actual induced half law. -/
def ChargedLower (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f : Full p→ℝ), (halfLaw h6).expect f=0 →
    -(76900*(p:ℝ)⁻¹)*nrm (halfLaw h6) f^2 ≤ kernelForm (halfLaw h6) (halfLaw h6) chargedError f f

theorem centered_lower (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (residual : ChargedLower p) (h6 : 6 ≤ Fintype.card (ZMod p)) (f : Full p→ℝ) (hf : (halfLaw h6).expect f=0) :
    -centerPrice (rad p)*nrm (halfLaw h6) f^2 ≤ kernelForm (halfLaw h6) (halfLaw h6) (normalizedK h6) f f := by
  let μ := halfLaw (F:=ZMod p) h6
  let n := nrm μ f^2
  let r := rad p
  have A := leading_lower (by omega : 4096≤p) h3 w h6 f hf
  have B := (abs_le.mp (nonstar_actual (by omega : 2^40≤p) h3 w ao four h6 f)).1
  have C := (abs_le.mp (covariance_26401 hp h3 w four h6 f)).1
  have D := residual h6 f hf
  have m := mass_refined hp h3 w ao four h6
  have Mpos : 0<M (p:=p) h6 := lt_of_lt_of_le (by norm_num : (0:ℝ)<148/100) (mass_lower hp h3 w ao four h6)
  have P := gate (rad_pos (p:=p)).le (rad_45 hp) m
  have s0 : 0 ≤ mainMass := by norm_num [mainMass,eta,t,sigma]
  rw [rad_sq] at B C D
  unfold normalizedK
  rw [Layer.kernelForm_div_const,le_div_iff₀ Mpos,charged_form h6 f hf]
  linarith only [mul_le_mul_of_nonneg_right P (sq_nonneg (nrm μ f)),
    mul_le_mul_of_nonneg_left A s0,mul_le_mul_of_nonneg_left B s0,
    mul_le_mul_of_nonneg_left C (sq_nonneg t),D]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem selected_lower (hp : pieceStart 32 ≤ p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (residual : ChargedLower p) : CoherentChamberLower p := by
  have P : pieceStart 32=2^45 := by decide +kernel
  have h45 : 2^45≤p := P ▸ hp
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  let μ := halfLaw (F:=ZMod p) h6
  let K := normalizedK (p:=p) h6
  let r := rad p
  have G : 0 ≤ centerPrice r := center_nonnegative rad_pos.le (rad_45 h45)
  have Wl := weilBound_of_target w p (by omega)
  have Hm := mass_lower h45 h3 Wl ao four h6
  have Mp : 0<M (p:=p) h6 := lt_of_lt_of_le (by norm_num : (0:ℝ)<148/100) Hm
  have sym := kernelForm_symm μ K (fun x y => by dsimp only [K,normalizedK,num]; rw [K0_symm y x,W_sym y x])
  have mass : kernelForm μ μ K (fun _ => 1) (fun _ => 1)=1 := by
    change kernelForm μ μ (fun x y => num x y/M h6) (fun _ => 1) (fun _ => 1)=1
    rw [Layer.kernelForm_div_const]; exact div_self Mp.ne'
  intro hn f
  have cap := envelope_lower μ (kernelForm μ μ K) sym mass G
    (mixed h45 h3 w ao four h6) (centered_lower h45 h3 Wl ao four residual h6) (f ∘ physical)
  have small : centerPrice r+(29*r)^2/(1+centerPrice r) ≤ finalPrice*r := by
    have d : (29*r)^2/(1+centerPrice r) ≤ (29*r)^2 :=
      div_le_self (sq_nonneg _) (by linarith only [G])
    unfold centerPrice at d ⊢; nlinarith only [d]
  have bq : (543445/100000:ℚ) ≤ (params 32 .chamber).g := by decide +kernel
  have br : finalPrice ≤ ((params 32 .chamber).g:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr bq
    push_cast at h
    exact h
  have root : Selected.root 32=.coherent := rfl
  rw [root,weighted_form h3 hn h6,norm hn h6]
  simp only [physical_weight,←mass_identity h3 hn h6]
  apply LE.le.trans _ cap
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact neg_le_neg (small.trans (mul_le_mul_of_nonneg_right br (rad_pos (p:=p)).le))

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
