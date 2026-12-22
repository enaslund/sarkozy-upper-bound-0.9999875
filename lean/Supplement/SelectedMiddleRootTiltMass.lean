module

public import Supplement.SelectedMiddleRootCollisionMass
public import Supplement.SelectedMiddleRootCollisionScores
public import Sarkozy.JointRows.PaleyGauss

/-! The physical individual-square normalization from the conditioned product of
the two cyclic components. The score estimates are used only on positive mass. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt

open Finset Sarkozy.PositiveRoots Sarkozy.Labellings Sarkozy.Cuts Sarkozy.PartV

variable {p : ℕ} [Fact p.Prime]

private theorem inj_of_mass (h : (injLabellings (ZMod p) compGraph).Nonempty)
    (x : Half (ZMod p)) (hx : (comp h).weight x ≠ 0) : Function.Injective x := by
  have hm : x ∈ injLabellings (ZMod p) compGraph := by
    by_contra hn
    exact hx (by simp [comp,graphLaw,hn])
  exact fun _ _ he => ((mem_injLabellings_iff_feasible _ _).mp hm).1 _ (mem_univ _) _ (mem_univ _) he

/-- The physical uniform root satisfies both score-moment inequalities, with the paper's
constants, for every prime above 36 congruent to 3 modulo 4. -/
theorem score_moments (hp : 36 < p) (h3 : p % 4 = 3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (recordGraph (Fin 2))).Nonempty) (j : Fin 3) :
    let q := 1 / (p:ℝ)
    let r := 1 / Real.sqrt (p:ℝ)
    |(graphLaw _ hn).expect (rootScore p j)| ≤ Layer.h0 q r ∧
    1 - 4*q - 36*q*Layer.BH r^2 - 2*q/(1-q) ≤ (graphLaw _ hn).expect (fun x => rootScore p j x^2) := by
  dsimp only
  have hc : (injLabellings (ZMod p) compGraph).Nonempty := by
    obtain ⟨x₀,hx₀⟩ := hn
    exact ⟨(splitC x₀).1,((mem_rec_iff x₀).mp hx₀).1⟩
  let μ := pairLaw hc
  let q := 1 / (p:ℝ)
  let r := 1 / Real.sqrt (p:ℝ)
  let H (x : PairSpace (ZMod p)) := rootScore p j (joinC x)
  let X (x : PairSpace (ZMod p)) := if μ.weight x = 0 then 0 else H x
  have hp' : (36:ℝ) < p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith only [hp']
  have hpos1 : (0:ℝ) < (p:ℝ)-1 := by linarith only [hp']
  have hs := Real.sqrt_pos.mpr hpos
  have hss := Real.sq_sqrt hpos.le
  have hr : 0 < r := by exact one_div_pos.mpr hs
  have hqr : q = r^2 := by dsimp only [q,r]; rw [div_pow,hss,one_pow]
  have hm1 := JointRows.PaleyGauss.chi_neg_one h3
  have hF := JointRows.PaleyGauss.ringChar_ne_two h3
  have hpairs (x : PairSpace (ZMod p)) (hx : μ.weight x ≠ 0) :
      x.1 ((scoreIdx j).1,0) ≠ x.1 ((scoreIdx j).1,1) ∧ x.2 ((scoreIdx j).2,0) ≠ x.2 ((scoreIdx j).2,1) := by
    obtain ⟨h1,h2⟩ : (comp hc).weight x.1 ≠ 0 ∧ (comp hc).weight x.2 ≠ 0 := mul_ne_zero_iff.mp hx
    exact ⟨(inj_of_mass hc x.1 h1).ne (by simp),(inj_of_mass hc x.2 h2).ne (by simp)⟩
  have hB (x : PairSpace (ZMod p)) (_hg : ¬ GInj x) (hnsp : ¬ spike j x) : |X x| ≤ 2+r := by
    by_cases hx : μ.weight x = 0
    · simp only [X,hx,↓reduceIte,abs_zero]; linarith only [hr]
    rw [show X x=H x by simp [X,hx],show H x = _ from rootScore_joinC_idx j x]
    simpa only [r,ZMod.card] using ordinary_score hF w (hpairs x hx).1 (hpairs x hx).2 hnsp
  have hA (x : PairSpace (ZMod p)) (_hg : ¬ GInj x) (hsp : spike j x) :
      |X x| ≤ 1/r ∧ (X x)^2 ≤ (1-2*q)^2/q := by
    by_cases hx : μ.weight x = 0
    · rw [show X x=0 by simp [X,hx],abs_zero,zero_pow (by decide : 2≠0)]
      exact ⟨by positivity,by dsimp only [q]; positivity⟩
    have step (b : ZMod p × ZMod p) {a : ZMod p × ZMod p} (ha : a.1≠a.2) (he : b=a ∨ b=a.swap) :
        pairScore a b = ((p:ℝ)-2)/Real.sqrt p := by
      rcases he with rfl | rfl
      · simpa only [ZMod.card] using spike_score ha
      · rw [score_swap]; simpa only [ZMod.card] using spike_score ha
    have he : X x = ((p:ℝ)-2)/Real.sqrt p := by
      rw [show X x=H x by simp [X,hx],show H x = _ from rootScore_joinC_idx j x]
      exact step _ (hpairs x hx).1 hsp
    have h2p : 0 ≤ (p:ℝ)-2 := by linarith only [hp']
    rw [he,abs_of_nonneg (div_nonneg h2p hs.le),div_pow,hss]
    constructor
    · change ((p:ℝ)-2)/Real.sqrt p ≤ 1/(1/Real.sqrt p)
      rw [one_div_one_div,div_le_iff₀ hs,← sq]; linarith only [hss]
    · dsimp only [q]; apply le_of_eq; field_simp
  have hweight (x : PairSpace (ZMod p)) : μ.weight x*X x = μ.weight x*H x ∧
      μ.weight x*(X x)^2 = μ.weight x*(H x)^2 := by
    by_cases hx : μ.weight x = 0 <;> simp [X,hx]
  obtain ⟨hmean,hsq⟩ := component_moment_hyps hm1 hF hc (scoreIdx j).1 (scoreIdx j).2
  rw [ZMod.card] at hmean hsq
  have hmean' : μ.expect X = q*r := by
    change (∑ x, μ.weight x*X x) = _
    rw [sum_congr rfl fun x _ => (hweight x).1]
    simpa only [H,rootScore_joinC_idx,μ,FiniteLaw.expect,q,r] using hmean
  have hsq' : 1-4*q ≤ μ.expect (fun x => (X x)^2) := by
    change _ ≤ ∑ x, μ.weight x*(X x)^2
    rw [sum_congr rfl fun x _ => (hweight x).2]
    simpa only [H,rootScore_joinC_idx,μ,FiniteLaw.expect,q] using hsq
  have hg := global_collision_mass hc
  have ha := equal_pair_mass hm1 hc j
  rw [ZMod.card] at hg ha
  have hg' : 36/(p:ℝ) = 36*q := by dsimp only [q]; ring
  have ha' : 2 / ((p:ℝ)*((p:ℝ)-1)) = 2*q^2/(1-q) := by
    dsimp only [q]; field_simp
  obtain ⟨h₁,h₂⟩ := root_normalization_b μ GInj (spike j) X hr hqr
    (by dsimp only [q]; rw [div_lt_div_iff₀ hpos (by norm_num : (0:ℝ)<2)]; linarith only [hp'])
    (by dsimp only [q]; rw [← div_eq_mul_one_div,div_lt_one hpos]; exact hp')
    (hg.trans_eq hg') (ha.trans_eq ha') hB hA hmean' hsq'
  rw [sum_congr rfl fun x _ => (hweight x).1,h0_eq_layer] at h₁
  rw [sum_congr rfl fun x _ => (hweight x).2] at h₂
  rw [gamma0_expect hn hc (rootScore p j),gamma0_expect hn hc (fun x => rootScore p j x^2)]
  exact ⟨h₁,h₂⟩

/-- Quantitative lower bound for the mass of every nonnegative individual-square tilt
of the actual record graph, in particular all six selected individual coefficients. -/
theorem individual_mass (hp : 36 < p) (h3 : p % 4 = 3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (recordGraph (Fin 2))).Nonempty) (u : ℚ) (hu : 0 ≤ u) :
    Layer.zI (u:ℝ) (1/(p:ℝ)) (1/Real.sqrt (p:ℝ)) ≤ (graphLaw _ hn).expect (individualWeight p u) :=
  Layer.tilt_mass_ge_zI _ _ hu (fun j => (score_moments hp h3 w hn j).1) (fun j => (score_moments hp h3 w hn j).2)

end Sarkozy.RecordInduction.MiddleRoot.Tilt
