module

public import Supplement.SelectedMiddleRootTiltPassiveInsertion

/-! The actual one-label and two-label passive transforms on the directed
triangle, measured with the normalizations of the layer score. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Passive
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.L20Cap

variable {p : ℕ} [Fact p.Prime]

noncomputable def single (j : Fin 3) (x : Config (ZMod p)) (s : ZMod p) := chi (s-x j)
noncomputable def double (j : Fin 3) (x : Config (ZMod p)) (s : ZMod p×ZMod p) :=
  single j x s.1 * single j x s.2

omit [Fact p.Prime] in
private theorem radius_sq : (1/Real.sqrt (p:ℝ))^2=1/(p:ℝ) := by
  rw [div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The passive adjoint of a single character has norm at most p⁻¹ᐟ². -/
theorem single_adj (hp2 : p≠2) (hn : (injLabellings (ZMod p) triangle).Nonempty) (j : Fin 3)
    (f : Config (ZMod p) → ℝ) :
    nrm (FiniteLaw.uniform (ZMod p)) (recAdj (graphLaw triangle hn) (single j) f) ≤
      1/Real.sqrt (p:ℝ)*nrm (graphLaw triangle hn) f := by
  apply nrm_recAdj_le _ _ _ (by positivity) _ f
  intro G
  apply nrm_le_of_sq_le _ _ (by positivity)
  let V (a : ZMod p) := ∑ s,chi (s-a)*G s
  have hb := Influence.opBound_paley hp2 G
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hb
  change ∑ a,V a ^ 2 ≤ (p:ℝ)*∑ s,G s^2 at hb
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [nrm_sq_expect,recOp,FiniteLaw.expect_uniform,ZMod.card,radius_sq,single]
  rw [PartV.graphLaw_vertex_uniform triangle hn j (fun a => (V a/(p:ℝ))^2),FiniteLaw.expect_uniform,ZMod.card]
  simp_rw [div_pow,←sum_div]
  field_simp
  exact hb

/-- The two-label synthesis has squared norm at most q(1−q). The looser q
suffices after multiplying the squared score by p. -/
theorem double_adj (hp2 : p≠2) (hn : (injLabellings (ZMod p) triangle).Nonempty) (j : Fin 3)
    (f : Config (ZMod p) → ℝ) :
    nrm (FiniteLaw.uniform (ZMod p×ZMod p)) (recAdj (graphLaw triangle hn) (double j) f) ≤
      1/Real.sqrt (p:ℝ)*nrm (graphLaw triangle hn) f := by
  apply nrm_recAdj_le _ _ _ (by positivity) _ f
  intro G
  apply nrm_le_of_sq_le _ _ (by positivity)
  let V (a : ZMod p) := ∑ s : ZMod p,∑ t : ZMod p, chi (s-a)*chi (t-a)*G (s,t)
  let H := ∑ s : ZMod p,∑ t : ZMod p, G (s,t)^2
  have hH : 0≤H := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have raw := SecondOrder.second_map_bound hp2 (fun s t => G (s,t))
  change 1/(p:ℝ)*(∑ a,(1/(p:ℝ)^2*V a)^2) ≤ 1/(p:ℝ)*(1-1/(p:ℝ))*(1/(p:ℝ)^2*H) at raw
  have h : 1/(p:ℝ)*(∑ a,(1/(p:ℝ)^2*V a)^2) ≤ 1/(p:ℝ)*(1/(p:ℝ)^2*H) := by
    apply raw.trans
    have q : 0≤1/(p:ℝ) := by positivity
    nlinarith only [mul_nonneg (sq_nonneg (1/(p:ℝ))) (mul_nonneg (by positivity : 0≤1/(p:ℝ)^2) hH)]
  simp only [nrm_sq_expect,recOp,FiniteLaw.expect_uniform,Fintype.sum_prod_type,
    Fintype.card_prod,ZMod.card,←sq,Nat.cast_pow,radius_sq,double,single]
  rw [PartV.graphLaw_vertex_uniform triangle hn j (fun a => (V a/(p:ℝ)^2)^2),FiniteLaw.expect_uniform,ZMod.card]
  change (∑ a,(V a/(p:ℝ)^2)^2)/(p:ℝ) ≤ 1/(p:ℝ)*(H/(p:ℝ)^2)
  simpa only [div_eq_mul_inv,mul_comm _ ((p:ℝ)⁻¹),mul_comm _ (((p:ℝ)^2)⁻¹),mul_one] using h

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Passive
