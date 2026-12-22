module

public import Supplement.PhysicalUpperLineDensePrices
public import Supplement.PhysicalUpperLineDenseOrders
public import Supplement.PhysicalUpperLineDenseRowWeights
public import Sarkozy.Peyre.Basic

/-! Physical row, column, and exact mixed-pair estimates over the entire
upper-prime interval beginning at P3. The old and component rows use
different insertion prices and are normalized on the same reference law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion
open Finset Sarkozy.Labellings Sarkozy.Peyre Sarkozy.PartV
open External (halfMass)
variable {p : ℕ} [Fact p.Prime] {s : Bool}

private theorem injective_of_feasible {x : I → ZMod p} (hx : x∈injLabellings (ZMod p) (halfGraph s)) :
    Function.Injective x := by
  have h := ((mem_injLabellings_iff_feasible _ _).mp hx).1
  exact fun {i j} eq => h i (mem_univ _) j (mem_univ _) eq

private theorem mass_bounds (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (s : Bool) :
    1-21/10000000 ≤ halfMass p s ∧ halfMass p s ≤ 1+21/10000000 := by
  have price := External.half_price h3 w s _ _ (External.half_order s)
  have fee := External.multipliers hp External.halfCost (21/10000000) (by norm_num) (by norm_num [External.halfCost])
  exact ⟨fee.1.trans price.1,price.2.trans fee.2⟩

private theorem unscale {M r t d : ℝ} (mass : 1-21/10000000 ≤ M ∧ M ≤ 1+21/10000000)
    (bounds : 1-t ≤ M*r ∧ M*r ≤ 1+t) (d0 : 0≤1-d) (d1 : 0≤1+d)
    (lo : (1+21/10000000)*(1-d) ≤ 1-t) (hi : 1+t ≤ (1-21/10000000)*(1+d)) :
    1-d≤r ∧ r≤1+d := by
  have mp : 0<M := by linarith only [mass.1]
  exact ⟨(mul_le_mul_iff_right₀ mp).mp ((mul_le_mul_of_nonneg_right mass.2 d0).trans (lo.trans bounds.1)),
    (mul_le_mul_iff_right₀ mp).mp (bounds.2.trans (hi.trans (mul_le_mul_of_nonneg_right mass.1 d1)))⟩

theorem old_row (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (x : I → ZMod p) (hx : x∈injLabellings (ZMod p) (halfGraph s)) :
    let r := row (halfLaw hn) (original s) x false
    1-1/4375 ≤ r ∧ r ≤ 1+1/4375 := by
  have b := External.scaled_price h3 w hn (original s) (old_edges s).1 x (injective_of_feasible hx)
    _ _ (External.old_order s)
  have eq := funext (External.single_kernel (original s) x)
  dsimp only at b
  rw [eq] at b
  have fee := External.multipliers hp External.oldCost (226/1000000) (by norm_num) (by norm_num [External.oldCost])
  exact unscale (mass_bounds hp h3 w s) ⟨fee.1.trans b.1,b.2.trans fee.2⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem component_row (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (v : Fin 3) (a : Fin 4)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (x : I → ZMod p)
    (hx : x∈injLabellings (ZMod p) (halfGraph (isRL v))) (flip : Bool) :
    let r := row (halfLaw hn) (component v a) x flip
    1-1/3750 ≤ r ∧ r ≤ 1+1/3750 := by
  let D := component v a
  have b := External.scaled_price h3 w hn (oriented flip D) (External.flip_unit D (External.component_unit v a) flip)
    x (injective_of_feasible hx) _ _ (External.single_order v a flip)
  have eq : External.kernel (oriented flip D) x = fun y => if flip then channelH D y x else channelH D x y := by
    funext y
    cases flip
    · exact External.single_kernel D x y
    · exact External.flip_kernel h3 D x y
  dsimp only at b
  rw [eq] at b
  have fee := External.multipliers hp External.singleCost (263/1000000) (by norm_num) (by norm_num [External.singleCost])
  exact unscale (mass_bounds hp h3 w (isRL v)) ⟨fee.1.trans b.1,b.2.trans fee.2⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem component_mixed (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (v : Fin 3) (a : Fin 4)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (z t : I → ZMod p)
    (hz : z∈injLabellings (ZMod p) (halfGraph (isRL v))) (ht : t∈injLabellings (ZMod p) (halfGraph (isRL v)))
    (dis : ∀ i j,z i≠t j) :
    (99:ℝ)/100 ≤ (halfLaw hn).expect (fun x => channelH (component v a) x z * channelH (component v a) x t) := by
  have inj : Function.Injective (External.pack z t) := by
    have ht' : Set.InjOn t (univ : Finset I) := fun _ _ _ _ eq => injective_of_feasible ht eq
    have hh := (External.whole_inj z t).mpr ⟨injective_of_feasible hz,ht',dis⟩
    simpa only [coe_univ,Set.injOn_univ] using hh
  have b := External.scaled_price h3 w hn (External.twice (component v a)) (External.twice_unit _ (External.component_unit v a))
    (External.pack z t) inj _ _ (External.mixed_order v a)
  dsimp only at b
  rw [funext (External.double_kernel h3 (component v a) z t)] at b
  have fee := External.multipliers hp External.mixedCost (98/10000) (by norm_num) (by norm_num [External.mixedCost])
  have rel := unscale (d:=(1:ℝ)/100) (mass_bounds hp h3 w (isRL v)) ⟨fee.1.trans b.1,b.2.trans fee.2⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [rel.1]

theorem normalizer_of_rows (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Coeff) (d : ℝ)
    (bounds : ∀ x ∈ injLabellings (ZMod p) (halfGraph s), 1-d≤row (halfLaw hn) D x false ∧ row (halfLaw hn) D x false ≤ 1+d) :
    1-d ≤ normalizer (halfLaw hn) D ∧ normalizer (halfLaw hn) D ≤ 1+d := by
  let μ := halfLaw hn
  have feasible (x : I → ZMod p) (hx : μ.weight x≠0) : x∈injLabellings (ZMod p) (halfGraph s) := by
    by_contra hn'
    exact hx (ite_eq_right hn')
  rw [normalizer_eq]
  have low := expect_mono_ae μ (f:=fun _ => 1-d) (g:=fun x => row μ D x false) (fun x hx => (bounds x (feasible x hx)).1)
  have high := expect_mono_ae μ (f:=fun x => row μ D x false) (g:=fun _ => 1+d) (fun x hx => (bounds x (feasible x hx)).2)
  simpa only [FiniteLaw.expect_const] using And.intro low high

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Insertion
