module

public import Supplement.PhysicalUpperStrictRecenter

/-! Construct the additive marginal repair for each of the four SS patterns. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict
open Finset Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.Structured

variable {p : ℕ} [Fact p.Prime] [Nonempty (Half (ZMod p))]

noncomputable def oneWay (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) :
    OneWayData (primeLaw φ (by omega : 166≤p) h3)
      (FiniteLaw.uniform (Half (ZMod p))) (FiniteLaw.uniform (Half (ZMod p))) := by
  let μ := FiniteLaw.uniform (Half (ZMod p))
  let r := (√(p:ℝ))⁻¹
  let P := primeLaw φ (by omega : 166≤p) h3
  let R := Prices.ratio r
  let m := Prices.mass r
  let ρ := Prices.contraction r
  let K := 8*R/√m
  let u : ℝ := 13*r^2
  have R₀ : 0<R := by unfold R Prices.ratio; positivity
  have u₀ : 0≤u := by dsimp [u]; positivity
  have rr : 0≤r := by dsimp [r]; positivity
  have ueq : u=13/(p:ℝ) := by dsimp [u,r]; rw [r_square]; ring
  have Req : R=1+13/(p:ℝ) := by dsimp [R,Prices.ratio,r]; rw [r_square]; ring
  have gates := Prices.physical_gates p hp
  have m₀ : 0 < m := gates.1
  have hc : ρ<1/2 := gates.2.1
  have hF := gates.2.2.1
  have hz : m≤normalizer p φ := paper_normalizer φ (by omega) h3
  have rho₀ : 0≤ρ := by
    dsimp [ρ,Prices.contraction,Prices.fullRate,Prices.leading,Prices.remainderRate]
    change 0≤R*((_+_*r)/m*r+(13*r^2)^2)
    positivity
  have K₀ : 0≤K := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have bound : u*(1+K/(1-ρ))=Prices.potentialRate r*r^2 := by
    dsimp only [u,K,ρ,R,m,Prices.potentialRate]; ring
  refine {
    U := u
    ρ := ρ
    K := K
    U_nonneg := u₀
    ρ_nonneg := rho₀
    ρ_lt_one := by linarith
    K_nonneg := K₀
    twoF_lt := by rw [bound]; linarith only [hF]
    dens_X := ?_
    dens_Y := ?_
    corr := centered_correlation φ hp h3
    sup := ?_ }
  · intro x
    rw [ueq,show mX P x=marginalWeight true φ x from sum_pair_row φ x]
    exact (densities φ (by omega : 166≤p) h3 true x).2.2.2
  · intro y
    rw [ueq,show mY P y=marginalWeight false φ y from sum_pair_column φ y]
    exact (densities φ (by omega : 166≤p) h3 false y).2.2.2
  · intro x y
    have hl : μ.weight x≤R*mX P x := by
      rw [Req,show mX P x=marginalWeight true φ x from sum_pair_row φ x]
      exact (densities φ (by omega : 166≤p) h3 true x).2.2.1
    have hr : μ.weight y≤R*mY P y := by
      rw [Req,show mY P y=marginalWeight false φ y from sum_pair_column φ y]
      exact (densities φ (by omega : 166≤p) h3 false y).2.2.1
    have hi : (indicator φ x y:ℝ) ≤ 1 := by classical unfold indicator; split <;> norm_num
    have d : rawDensity φ x y≤64/m := by
      unfold rawDensity
      exact (div_le_div_of_nonneg_right (show 64*(indicator φ x y:ℝ)≤64 by linarith) (m₀.le.trans hz)).trans
        (div_le_div_of_nonneg_left (by norm_num) m₀ hz)
    have prod := mul_le_mul hl hr (μ.nonneg y) (mul_nonneg R₀.le (mX_nonneg P x))
    have kk : 64/m*(R*R)=K^2 := by
      dsimp only [K]; rw [div_pow,Real.sq_sqrt m₀.le]; ring
    change pairWeight φ x y≤K^2*mX P x*mY P y
    rw [←raw_pair_weight]
    calc _ ≤ (μ.weight x*μ.weight y)*(64/m) := mul_le_mul_of_nonneg_left d (mul_nonneg (μ.nonneg _) (μ.nonneg _))
         _ ≤ ((R*mX P x)*(R*mY P y))*(64/m) := mul_le_mul_of_nonneg_right prod (by positivity)
         _ = _ := by rw [←kk]; ring

theorem repair_size (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) :
    let r := (√(p:ℝ))⁻¹
    (oneWay φ hp h3).F=Prices.potentialRate r*r^2 := by
  intro r
  dsimp only [OneWayData.F,oneWay,Prices.potentialRate]; ring

/-- The repaired law on the actual pair of injections, positive on every
accepted pair, with exactly uniform nine-label marginals on both sides. -/
noncomputable def repaired (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) :
    FiniteLaw (Half (ZMod p) × Half (ZMod p)) where
  weight z := (1+(oneWay φ hp h3).f z.1+(oneWay φ hp h3).g z.2)*(primeLaw φ (by omega : 166≤p) h3).weight z
  nonneg z := mul_nonneg ((oneWay φ hp h3).one_add_pos _ _).le ((primeLaw φ (by omega : 166≤p) h3).nonneg z)
  total := by
    have h := (oneWay φ hp h3).marg_fst (fun _ => 1)
    simp only [mul_one,FiniteLaw.expect_const] at h
    simpa only [FiniteLaw.expect,mul_comm] using h

theorem repaired_marginals (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) (f : Half (ZMod p) → ℝ) :
    (repaired φ hp h3).expect (fun z => f z.1)=(FiniteLaw.uniform _).expect f ∧
    (repaired φ hp h3).expect (fun z => f z.2)=(FiniteLaw.uniform _).expect f := by
  have rew (h : Half (ZMod p) × Half (ZMod p) → ℝ) : (repaired φ hp h3).expect h =
      (primeLaw φ (by omega : 166≤p) h3).expect (fun z => (1+(oneWay φ hp h3).f z.1+(oneWay φ hp h3).g z.2)*h z) := by
    unfold FiniteLaw.expect
    apply sum_congr rfl; intro z _
    change (_*_)*_= _*(_*_)
    ring
  rw [rew,rew]
  exact ⟨(oneWay φ hp h3).marg_fst f,(oneWay φ hp h3).marg_snd f⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
