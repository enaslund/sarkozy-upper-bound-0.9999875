module

public import Supplement.PhysicalUpperLineMatchingRaw
public import Supplement.PhysicalUpperLineMatchingBalance

/-! The raw six-edge law contracts its own centered subspaces. This gives
two small additive corrections restoring the physical CL marginals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.F7Repair Sarkozy.UpperComparison
open Sarkozy.PartV Sarkozy.SpectralC Nine.Soft.Stars.Insertion
variable {p : ℕ} [Fact p.Prime]
variable (hn : (injLabellings (ZMod p) G).Nonempty) (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
local notation "μ" => marginal hn
local notation "ν" => rawPair hn hp h3 w

private theorem raw_centered (f g : Y p→ℝ) (hf : (margX ν).expect f=0) (hg : (margY ν).expect g=0) :
    |form ν f g|≤(1/1000000)*nrm (margX ν) f*nrm (margY ν) g := by
  obtain ⟨af,nf⟩ := close_marginal μ (margX ν) (fun x=>(raw_deficit hn hp h3 w x).1) f hf
  obtain ⟨ag,ng⟩ := close_marginal μ (margY ν) (fun x=>(raw_deficit hn hp h3 w x).2) g hg
  have h := raw_ordered hn hp h3 w f g
  obtain ⟨_,_,r0,ru,_⟩ := radii hp
  have z := (abs_le.mp (actual_mass hn hp h3 w)).1
  have zpos := mass_pos hn hp h3 w
  have zlo : 1/2≤ mass hn := by linarith
  have n0 := nrm_nonneg (margX ν) f
  have n1 := nrm_nonneg (margY ν) g
  have a := mul_le_mul af ag (abs_nonneg _) (mul_nonneg (by norm_num) n0)
  rw [←abs_mul] at a
  have b := mul_le_mul nf ng (nrm_nonneg ..) (mul_nonneg (by norm_num) n0)
  have center : |(μ).expect f*(μ).expect g/mass hn|≤2*((471/1000000)^2)*(nrm (margX ν) f*nrm (margY ν) g) := by
    rw [abs_div,abs_of_pos zpos,div_le_iff₀ zpos]
    nlinarith only [a,mul_le_mul_of_nonneg_right zlo (mul_nonneg n0 n1)]
  have order : |form ν f g-(μ).expect f*(μ).expect g/mass hn|≤
      (10005/10000)*(1/8000000)*(1001/1000)^2*(nrm (margX ν) f*nrm (margY ν) g) := by
    have small := mul_le_mul_of_nonneg_right ru (mul_nonneg (nrm_nonneg μ f) (nrm_nonneg μ g))
    exact h.trans (by nlinarith only [small,b])
  have sum := abs_add_le (form ν f g-(μ).expect f*(μ).expect g/mass hn) ((μ).expect f*(μ).expect g/mass hn)
  rw [sub_add_cancel] at sum
  nlinarith only [sum,center,order,mul_nonneg n0 n1]

theorem physical_contract (g : SY ν→ℝ) (hg : g∈LE.rightSpace ν μ) :
    nrm (resX ν) (condA ν g)≤(1/1000000)*nrm (resY ν) g := by
  let f := condA ν g
  have hf := LE.condA_invariantSpace g hg
  have h := raw_centered hn hp h3 w (extX ν f) (extY ν g)
    ((margX_expect_extX ν f).trans hf.1) ((margY_expect_extY ν g).trans hg.1)
  have eq : form ν (extX ν f) (extY ν g)=nrm (resX ν) f^2 := by
    change (ν).expect (fun z=>extX ν f z.1*extY ν g z.2)=_
    rw [←resP_expect ν (fun z=>extX ν f z.1*extY ν g z.2)]
    simp only [extX_val,extY_val]
    rw [resP_condA,nrm_sq_eq]
  rw [eq,abs_of_nonneg (sq_nonneg _),nrm_margX_extX,nrm_margY_extY] at h
  rcases (nrm_nonneg (resX ν) f).eq_or_lt with zero|pos
  · change nrm (resX ν) f≤_
    rw [←zero]
    exact mul_nonneg (by norm_num) (nrm_nonneg ..)
  · apply le_of_mul_le_mul_right (a:=nrm (resX ν) f) _ pos
    nlinarith only [h]

noncomputable def invariant : LE.InvariantEstimates ν μ where
  U := 471/1000000
  K := 9
  ρ := 1/1000000
  N := 1
  N_pos := le_rfl
  K_nonneg := by norm_num
  ρ_nonneg := by norm_num
  ρ_lt := by norm_num
  density_left x := (raw_deficit hn hp h3 w x).1
  density_right x := (raw_deficit hn hp h3 w x).2
  contract := physical_contract hn hp h3 w
  density_sup := raw_sup hn hp h3 w
  gate := by
    have h := cap_small _ (residual_small ν μ (raw_deficit hn hp h3 w))
    linarith

theorem potentials : ∃ a b : Y p→ℝ, (∀x,|a x|≤943/1000000) ∧ (∀y,|b y|≤943/1000000) ∧
    (∀ x,∑y,(ν).weight (x,y)*(1+a x+b y)=(μ).weight x) ∧
    (∀ y,∑x,(ν).weight (x,y)*(1+a x+b y)=(μ).weight y) := by
  let D := invariant hn hp h3 w
  obtain ⟨a,b,ha,hb,L,R⟩ := D.toNeumann.exists_repair
  have h := cap_small _ (residual_small ν μ (raw_deficit hn hp h3 w))
  exact ⟨a,b,fun x=>(ha x).trans h,fun x=>(hb x).trans h,L,R⟩

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
