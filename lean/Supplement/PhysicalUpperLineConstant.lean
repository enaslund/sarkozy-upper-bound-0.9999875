module

public import Supplement.PhysicalUpperLineEdgeSigned
public import Supplement.PhysicalUpperLEGeometry

/-! The LC replacement at a single prime. Two independent copies of the
original graph law are joined along the specified strict Paley edge. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineConstant
open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.PartVLaws Sarkozy.UpperComparison
open Sarkozy.TraceMixing Sarkozy.Recentering
abbrev state : PType × PType := (.L,.C)
abbrev V := ZMod 6 × Fin 3 × Fin 2
abbrev G := fieldGraph .L .E (Fin 2)
abbrev X (p : ℕ) := V → ZMod p
def s : V := (0,0,0)
def t : V := (2,0,0)

def read {p : ℕ} (z : X p × X p) (v : V) : ZMod p :=
  if v.2.2=0 then z.1 (v.1,v.2.1,0) else z.2 (v.1,v.2.1,0)

variable {p : ℕ} [Fact p.Prime] (hn : (injLabellings (ZMod p) G).Nonempty)
local notation "m" => graphLaw G hn

theorem uniform (i : V) : LineEdge.UniformAt m (· i) := graphLaw_vertex_uniform G hn i

noncomputable abbrev pairLaw (h3 : p%4=3) := LineEdge.law m (· s) (· t) (uniform hn t) (by omega : p≠2)

theorem angle (h3 : p%4=3) : LineEdge.CoordinateAngle m (· s) (· t) (Nine.Soft.Stars.Frame.single p) := by
  apply LineEdge.affine_angle h3 _ _ _ (by decide +kernel : s≠t)
  · exact fun a c x ha hx => graphLaw_weight_affine' p _ hn ((quadraticChar_one_iff_isSquare ha).mpr hx) c x
  · intro x i j hx hij eq
    apply hij
    exact ((mem_injLabellings_iff_feasible _ _).mp ((graphLaw_weight_ne_zero G hn x).mp hx)).1
      i (mem_univ _) j (mem_univ _) eq

theorem prime_signed (hp : 2^47≤p) (h3 : p%4=3) (f g : X p → ℝ) (hf : (m).expect f=0) (hg : (m).expect g=0) :
    let a := (pairLaw hn h3).expect fun z => f z.1*g z.2
    let b := (pairLaw hn h3).expect fun z => g z.1*f z.2
    let C := ((50001/100000)*SpectralC.rp p)*nrm m f*nrm m g
    |(a+b)/2|≤C ∧ |(a-b)/2|≤C := by
  have h := LineEdge.signed m (· s) (· t) (uniform hn s) (uniform hn t) (Real.sqrt_nonneg _)
    (angle hn h3) h3 f g hf hg
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (LineEdge.sharp_radius hp)
    (show 0≤nrm m f from Real.sqrt_nonneg _)) (show 0≤nrm m g from Real.sqrt_nonneg _)
  exact ⟨h.1.trans c,h.2.trans c⟩

noncomputable def prime (φ : pattern state) (h3 : p%4=3) : PrimeLayerLaw p state φ where
  law := (pairLaw hn h3).map read
  feasible y hy k := by
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    have hz' : (m).weight z.1*((m).weight z.2*LineEdge.kernel (z.1 s) (z.2 t))≠0 := hz
    have h1 := (graphLaw_weight_ne_zero G hn _).mp (left_ne_zero_of_mul hz')
    have h2 := (graphLaw_weight_ne_zero G hn _).mp (left_ne_zero_of_mul (right_ne_zero_of_mul hz'))
    fin_cases k
    · exact layer_feasible .L .E 0 z.1 h1
    · exact layer_feasible .L .E 0 z.2 h2
  queries y hy j := by
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    exact LineEdge.accepts m (· s) (· t) (uniform hn t) (by omega) z.1 z.2 hz
  translate c y := by
    let e : X p ≃ X p := Equiv.piCongrRight (fun _ => Equiv.addRight c)
    apply Sarkozy.F7Repair.map_weight_equivariant (pairLaw hn h3) read (e.prodCongr e) e _ _ y
    · intro z
      change (m).weight (e z.1)*((m).weight (e z.2)*LineEdge.kernel ((e z.1) s) ((e z.2) t))=_
      have eq (x : X p) : (m).weight (e x)=(m).weight x := graphLaw_weight_translate G hn c x
      rw [eq,eq]
      change _*(_*((p:ℝ)*NormBoundsPaper.kP p ((z.2 t+c)-(z.1 s+c))))=_
      rw [add_sub_add_right_eq_sub]
      rfl
    · intro z
      funext v
      change read _ v=read z v+c
      dsimp only [read]
      split <;> rfl

end Sarkozy.RecordInduction.UpperRepair.LineConstant
