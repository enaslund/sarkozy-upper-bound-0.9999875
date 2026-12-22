module

public import Supplement.SelectedMiddleCoherentLayerPrices
public import Supplement.MiddleRootPrimeInputs
public import Sarkozy.Cuts.Envelope
public import Sarkozy.Cuts.Tilt

/-! The coherent layer on piece 32. The raw expansion of the fixed-chart operator,
equation `eq:merge-local-I-42` in the paper, implies the two selected prime bounds.
The scale of the raw kernel cancels when its constant entry is normalized. -/

@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer

open Sarkozy.Labellings Sarkozy.PartV Sarkozy.Cuts Sarkozy.Recentering
open Sarkozy.BlockInputs Sarkozy.BlockSpecPaper Sarkozy.BlockAdapter

section Raw
variable {X : Type*} [Fintype X]

/-- Raw fixed-chart expansion. The centered leading form kills constants, with the
paper's lower order and upper norm. A single bilinear error controls the mass, the
marginal defect and the centered quadratic error. -/
def RawExpansion (μ : FiniteLaw X) (T : (X→ℝ) →ₗ[ℝ] (X→ℝ) →ₗ[ℝ] ℝ) (q r : ℝ) : Prop :=
  ∃ (mass : ℝ) (L : (X→ℝ) →ₗ[ℝ] (X→ℝ) →ₗ[ℝ] ℝ),
    (∀ f, L f (fun _ => 1)=0) ∧
    (∀ f, μ.expect f=0 →
      -(z*(219/100)*gamma r*r)*nrm μ f^2 ≤ L f f ∧
      L f f ≤ (4*z*gamma r*r)*nrm μ f^2) ∧
    ∀ f g, |mass*T f g-z*μ.expect f*μ.expect g-L f g| ≤
      errorCoeff q r*q*nrm μ f*nrm μ g

private theorem caps (μ : FiniteLaw X) (T : (X→ℝ) →ₗ[ℝ] (X→ℝ) →ₗ[ℝ] ℝ)
    (sym : ∀ f g, T f g=T g f) (unit : T (fun _ => 1) (fun _ => 1)=1)
    {q r : ℝ} (hr : 0<r) (heq : r^2=q) (hqQ : q≤(Q:ℝ)) (hrR : r≤(R:ℝ))
    (raw : RawExpansion μ T q r) (f : X→ℝ) :
    -((params 32 .layer).g*r)*nrm μ f^2 ≤ T f f ∧
    T f f ≤ (1+(params 32 .layer).B*q)*nrm μ f^2 := by
  obtain ⟨mass,L,kill,order,rem⟩ := raw
  have hq : 0≤q := heq ▸ sq_nonneg r
  have hC : 0≤(C:ℝ) := by norm_num [C]
  have hM : (0:ℝ)<M := by exact_mod_cast endpoint.2.2.2.2.1
  have hE : 0≤(E:ℝ) := by unfold E; push_cast; positivity
  have hA : 0≤(A:ℝ) := by norm_num [A,M,C,R,Q,z,eta,tilt,gamma]
  have hD : (D:ℝ)<1 := by exact_mod_cast endpoint.2.2.2.2.2.1
  have hR : (0:ℝ)≤R := hr.le.trans hrR
  have zpos : (0:ℝ)≤z := by norm_num [z,tilt,eta]
  have hG : gamma r≤gamma (R:ℝ) := by unfold gamma; gcongr
  have rz : (z (K:=ℝ))=(z:ℚ) := by norm_num [z,eta,tilt]
  have gR : gamma (R:ℝ)=(gamma R:ℚ) := by norm_num [gamma,R]
  have csmall := error_le hq hr.le hqQ hrR
  have err (u v) : |mass*T u v-z*μ.expect u*μ.expect v-L u v|≤(C:ℝ)*q*nrm μ u*nrm μ v :=
    (rem u v).trans (by gcongr <;> exact Real.sqrt_nonneg _)
  have err1 := abs_le.mp (err (fun _ => 1) (fun _ => 1))
  simp only [unit,kill,FiniteLaw.expect_const,nrm_one,mul_one,sub_zero] at err1
  have hm : (M:ℝ)≤ mass := by
    have h := mul_le_mul_of_nonneg_left hqQ hC
    unfold M; push_cast; rw [←rz]; linarith only [err1.1,h]
  have massPos := hM.trans_le hm
  have mixed (u) (hu : μ.expect u=0) : |T u (fun _ => 1)|≤(E:ℝ)*q*nrm μ u := by
    have b := err u (fun _ => 1)
    simp only [hu,kill,mul_zero,zero_mul,sub_zero,nrm_one,mul_one,abs_mul,abs_of_pos massPos] at b
    have prod : (E:ℝ)*q*nrm μ u*mass≥(E:ℝ)*q*nrm μ u*M :=
      mul_le_mul_of_nonneg_left hm (by positivity [Real.sqrt_nonneg (ip μ u u)])
    have cM : (E:ℝ)*M=C := by unfold E; push_cast; field_simp
    apply le_of_mul_le_mul_left (a:=mass) _ massPos
    linarith only [b,prod,congrArg (fun x:ℝ => x*q*nrm μ u) cM]
  have centered (u) (hu : μ.expect u=0) :
      -((A:ℝ)*r)*nrm μ u^2 ≤ T u u ∧ T u u ≤ (D:ℝ)*nrm μ u^2 := by
    have b := abs_le.mp (err u u)
    simp only [hu,mul_zero,sub_zero] at b
    obtain ⟨lo,hi⟩ := order u hu
    have AM : (A:ℝ)*M=z*(219/100)*gamma (R:ℝ)+C*R := by
      unfold A; push_cast; rw [rz,gR]; field_simp
    have DM : (D:ℝ)*M=(4*z*gamma (R:ℝ)+C*R)*R := by
      unfold D; push_cast; rw [rz,gR]; field_simp
    have d0 : (0:ℝ)≤D := by norm_num [D,M,C,Q,R,z,tilt,eta,gamma]
    have cross : (C:ℝ)*q ≤ C*R*r := by
      rw [←heq]; linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrR hr.le) hC]
    have lc : z*(219/100)*gamma r*r+(C:ℝ)*q ≤ (A:ℝ)*r*M := by
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (show 0≤(z:ℝ)*(219/100) by positivity)) hr.le,
        cross,congrArg (fun x:ℝ => x*r) AM]
    have uc : 4*z*gamma r*r+(C:ℝ)*q ≤ (D:ℝ)*M := by
      rw [DM]
      have g0 : 0≤gamma r := by unfold gamma; positivity
      have a := mul_le_mul (mul_le_mul_of_nonneg_left hG (show 0≤4*(z:ℝ) by positivity))
        hrR hr.le (by positivity [g0.trans hG])
      have a' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrR hR) hC
      linarith only [a,cross,a']
    constructor
    · apply le_of_mul_le_mul_left (a:=mass) _ massPos
      linarith only [b.1,lo,mul_le_mul_of_nonneg_right lc (sq_nonneg (nrm μ u)),
        mul_le_mul_of_nonneg_right hm (show 0≤(A:ℝ)*r*nrm μ u^2 by positivity)]
    · apply le_of_mul_le_mul_left (a:=mass) _ massPos
      linarith only [b.2,hi,mul_le_mul_of_nonneg_right uc (sq_nonneg (nrm μ u)),
        mul_le_mul_of_nonneg_right hm (show 0≤(D:ℝ)*nrm μ u^2 by positivity)]
  have Ar : 0≤(A:ℝ)*r := mul_nonneg hA hr.le
  have lo := envelope_lower μ T sym unit Ar mixed (fun u hu => (centered u hu).1) f
  have hi := envelope_upper μ T sym unit hD mixed (fun u hu => (centered u hu).2) f
  have small : ((E:ℝ)*q)^2≤(E:ℝ)^2*Q*q := by
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqQ hq) (sq_nonneg (E:ℝ))]
  have small' : (E:ℝ)^2*Q*q≤(E:ℝ)^2*Q*R*r := by
    rw [←heq]
    have Q0 := hq.trans hqQ
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrR hr.le) (show 0≤(E:ℝ)^2*Q by positivity)]
  have g : (A:ℝ)+E^2*Q*R≤(params 32 .layer).g := by exact_mod_cast endpoint.2.2.2.2.2.2.1
  have B : (E:ℝ)^2*Q/(1-D)≤(params 32 .layer).B := by exact_mod_cast endpoint.2.2.2.2.2.2.2
  constructor
  · apply LE.le.trans _ lo
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have div := div_le_self (sq_nonneg ((E:ℝ)*q)) (by linarith only [Ar] : 1≤1+(A:ℝ)*r)
    linarith only [div,small,small',mul_le_mul_of_nonneg_right g hr.le]
  · apply hi.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hd := sub_pos.mpr hD
    have a := div_le_div_of_nonneg_right small hd.le
    have b := mul_le_mul_of_nonneg_right B hq
    simp only [div_eq_mul_inv] at a b ⊢
    linarith only [a,b]

end Raw

variable {p : ℕ} [Fact p.Prime]

/-- The raw operator is a scalar multiple of the actual coherent law’s fixed-chart
form. The quantified scale allows any normalization of the untilted cut kernel. -/
def AtPrimeRaw (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ hn : (injLabellings (ZMod p) recordLayer.G).Nonempty,
    RawExpansion (recordLayer.halfLaw hn) (recordLayer.cutFormW hn (weight p .coherent))
      (p:ℝ)⁻¹ (Real.sqrt p)⁻¹

theorem selected (hp : pieceStart 32≤p) (raw : AtPrimeRaw p) : AtPrime 32 .layer p := by
  have start : pieceStart 32=2^45 := by decide +kernel
  obtain ⟨hr,heq,hqQ,hrR⟩ := prime_radius (start ▸ hp : 2^45≤p)
  intro hn f
  let w := weight p .coherent
  let μ := recordLayer.halfLaw hn
  let T := recordLayer.cutFormW hn w
  have sym : ∀ u v, T u v=T v u := kernelForm_symm μ _ (fun x y => wKer_symm recordLayer hn (layer_flip p .coherent) y x)
  have unit : T (fun _ => 1) (fun _ => 1)=1 := by
    rw [show T=recordLayer.cutFormW hn w from rfl,←recordLayer.expect_cut_form_w]
    simpa only [mul_one] using div_self (expect_pos_of_pos (graphLaw recordLayer.G hn) (weight_pos p .coherent)).ne'
  have both := caps μ T sym unit hr heq hqQ hrR (raw hn) f
  refine ⟨both.1, ?_⟩
  change T f f ≤ (1+((params 32 .layer).B:ℝ)/p)*nrm μ f^2
  rw [div_eq_mul_inv]
  exact both.2

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
