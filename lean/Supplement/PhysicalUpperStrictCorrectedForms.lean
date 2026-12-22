module

public import Supplement.PhysicalUpperStrictRepair
public import Sarkozy.Structured.CenteredTransport

/-! Corrected symmetric, skew and full norms of the physical SS law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict
open Finset Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.Structured Sarkozy.Cuts

variable {p : ℕ} [Fact p.Prime] [Nonempty (Half (ZMod p))]

private theorem density_integral (φ : Pattern) (hp : 166≤p) (h3 : p%4=3)
    (F : Half (ZMod p) × Half (ZMod p) → ℝ) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    (primeLaw φ hp h3).expect F=μ.expect (fun x => μ.expect (fun y => F (x,y)*rawDensity φ x y)) := by
  intro μ
  unfold FiniteLaw.expect
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  change (∑ y,pairWeight φ x y*F (x,y))=μ.weight x*∑ y,μ.weight y*(F (x,y)*rawDensity φ x y)
  rw [mul_sum]
  apply sum_congr rfl; intro y _
  rw [←raw_pair_weight]; dsimp [μ]; ring

private theorem marg_forms (φ : Pattern) (hp : 166≤p) (h3 : p%4=3) (x : Half (ZMod p)) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    μ.expect (rawDensity φ x)=marginalDensity true φ x ∧
    μ.expect (fun y => rawDensity φ y x)=marginalDensity false φ x := by
  intro μ
  have pos : 0<μ.weight x := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  constructor
  · apply (mul_left_cancel₀ pos.ne')
    rw [(densities φ hp h3 true x).1,←sum_pair_row]
    unfold FiniteLaw.expect;rw [mul_sum]
    apply sum_congr rfl; intro y _; rw [←raw_pair_weight]; exact (mul_assoc _ _ _).symm
  · apply (mul_left_cancel₀ pos.ne')
    rw [(densities φ hp h3 false x).1,←sum_pair_column]
    unfold FiniteLaw.expect; rw [mul_sum]
    apply sum_congr rfl; intro y _; rw [←raw_pair_weight]; dsimp only [μ]; ring

private theorem kform_eq (φ : Pattern) (hp : 166≤p) (h3 : p%4=3) (f g : Half (ZMod p) → ℝ) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    kform μ μ (Function.uncurry (rawDensity φ)) f g = kernelForm μ μ (rawDensity φ) f g :=
  (density_integral φ hp h3 (fun z => f z.1*g z.2)).symm.trans (pair_expect φ hp h3 f g)

private theorem correction (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) (f g : Half (ZMod p) → ℝ)
    (hf : (FiniteLaw.uniform _).expect f=0) (hg : (FiniteLaw.uniform _).expect g=0) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    let r := (√(p:ℝ))⁻¹
    let Q := pairForm (repaired φ hp h3) Prod.fst Prod.snd
    |Q f g-kernelForm μ μ (rawDensity φ) f g| ≤ Prices.correctionRate r*r*nrm μ f*nrm μ g := by
  intro μ r Q
  let D := oneWay φ hp h3
  let P := primeLaw φ (by omega : 166≤p) h3
  let K := Function.uncurry (rawDensity φ (p:=p))
  have hm : μ.expect (fun x => μ.expect (fun y => K (x,y)))=1 := by
    have h := density_integral φ (by omega : 166≤p) h3 (fun _=>1)
    simpa only [μ,K,Function.uncurry_apply_pair,one_mul,FiniteLaw.expect_const] using h.symm
  have e (f g : Half (ZMod p) → ℝ) : Q f g-kernelForm μ μ (rawDensity φ) f g=
      kform μ μ (fun z => (D.f z.1+D.g z.2)*K z) f g := by
    have rep : Q f g=P.expect (fun z => (1+D.f z.1+D.g z.2)*(f z.1*g z.2)) := by
      change (∑ z, ((1+D.f z.1+D.g z.2)*P.weight z)*(f z.1*g z.2))=_
      unfold FiniteLaw.expect
      apply sum_congr rfl; intro z _; ring
    rw [rep,←pair_expect φ (by omega : 166≤p) h3,density_integral,density_integral]
    unfold kform
    rw [←FiniteLaw.expect_sub]
    apply μ.expect_congr; intro x
    rw [←FiniteLaw.expect_sub]
    apply μ.expect_congr; intro y
    dsimp [K]; ring
  have c₀ : 0≤Prices.fullRate r*r := by
    have hm₀ := (Prices.physical_gates p hp).1
    dsimp [r,Prices.fullRate,Prices.leading,Prices.remainderRate]; positivity
  have cen (a b) (ha : μ.expect a=0) (hb : μ.expect b=0) :
      |kform μ μ (centeredKernel μ K) a b|≤Prices.fullRate r*r*nrm μ a*nrm μ b := by
    rw [←kform_eq_centeredKernel _ _ _ _ ha hb,kform_eq φ (by omega : 166≤p) h3]
    exact (paper_forms φ hp h3 a b ha hb).2.2
  have delL : nrm μ (deltaL μ K)≤13*r^2 := by
    apply Structured.nrm_le_of_abs_le _ _ (by positivity); intro x
    change |μ.expect (rawDensity φ x)-1|≤_
    rw [(marg_forms φ (by omega : 166≤p) h3 x).1]
    apply ((densities φ (by omega : 166≤p) h3 true x).2.1).trans_eq
    dsimp [r]; rw [r_square]; ring
  have delR : nrm μ (deltaR μ K)≤13*r^2 := by
    apply Structured.nrm_le_of_abs_le _ _ (by positivity); intro x
    change |μ.expect (fun y => rawDensity φ y x)-1|≤_
    rw [(marg_forms φ (by omega : 166≤p) h3 x).2]
    apply ((densities φ (by omega : 166≤p) h3 false x).2.1).trans_eq
    dsimp [r]; rw [r_square]; ring
  rw [e]
  have h := centered_correction_norm μ K hm c₀ D.F_nonneg cen delL delR D.f D.g D.abs_f_le D.abs_g_le f g hf hg
  apply h.trans_eq
  dsimp only [D]; rw [repair_size]
  dsimp only [Prices.correctionRate,r]; ring

private theorem perturb {a a' b b' s c : ℝ} (u : |a-b|≤c) (v : |a'-b'|≤c)
    (h : |(b+b')/2| ≤ s ∧ |(b-b')/2| ≤ s) :
    |(a+a')/2| ≤ s+c ∧ |(a-a')/2| ≤ s+c := by
  obtain ⟨u₁,u₂⟩ := abs_le.mp u
  obtain ⟨v₁,v₂⟩ := abs_le.mp v
  obtain ⟨⟨p₁,p₂⟩,⟨q₁,q₂⟩⟩ := (show _ ∧ _ from And.intro (abs_le.mp h.1) (abs_le.mp h.2))
  simp only [abs_le]; exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Both signs of the actual additive repair have the sharp coefficient used
in §26. The full bound is retained for tensor supports of size at least two. -/
theorem corrected (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) (f g : Half (ZMod p) → ℝ)
    (hf : (FiniteLaw.uniform _).expect f=0) (hg : (FiniteLaw.uniform _).expect g=0) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    let r := (√(p:ℝ))⁻¹
    let Q := pairForm (repaired φ hp h3) Prod.fst Prod.snd
    let n := nrm μ f*nrm μ g
    |(Q f g+Q g f)/2| ≤ Prices.skew r*r*n ∧ |(Q f g-Q g f)/2| ≤ Prices.skew r*r*n ∧
      |Q f g| ≤ (Prices.fullRate r+Prices.correctionRate r)*r*n := by
  intro μ r Q n
  have raw := paper_forms φ hp h3 f g hf hg
  have fix := correction φ hp h3 f g hf hg
  have fix' := correction φ hp h3 g f hg hf
  let T := kernelForm μ μ (rawDensity φ (p:=p))
  have h := perturb fix (by convert fix' using 1; ring) ⟨raw.1,raw.2.1⟩
  have E : ((Prices.leading r*r/2+Prices.remainderRate r*r^2)/Prices.mass r)*n+
      Prices.correctionRate r*r*nrm μ f*nrm μ g = Prices.skew r*r*n := by
    unfold Prices.skew; dsimp only [n]; ring
  refine ⟨h.1.trans_eq E,h.2.trans_eq E,?_⟩
  calc |Q f g| = |(Q f g-T f g)+T f g| := by rw [sub_add_cancel]
       _ ≤ |Q f g-T f g|+|T f g| := abs_add_le _ _
       _ ≤ _ := (add_le_add fix raw.2.2).trans_eq (by dsimp only [n]; ring)

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
