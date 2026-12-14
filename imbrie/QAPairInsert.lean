import imbrie.QFEtStart

/-! # Add one coordinate to the prefix estimate without increasing any column sum -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel QFEtStart

namespace QAPair
variable {e : CD.Key} {r : QPT1Price.RowKey} {x y z : QPT1Price.coords e → ℝ} {k : QPT1Price.coords e}
  {S : Finset (QPT1Price.coords e)} {F : QPRun.RuleFam} {γ W ε us : ℝ} {L : ℕ}
  {φ : QPT1Price.coords e → Fin L → ℝ} {σ : QRS4C.Sec}

def join {ι : Type} (k : QPT1Price.coords e) (a b : QPT1Price.coords e → ι → ℝ) (j : QPT1Price.coords e) :=
  if j = k then a j else b j

theorem norm_insert {ι : Type} (a b : QPT1Price.coords e → ι → ℝ) (i : ι)
    (hk : k ∉ S) (hz : z k = y k) (hz' : ∀ j ∈ S, z j = x j)
    {u v w : Op L}
    (ha : ‖v-u‖ ≤ ∑ j ∈ ({k} : Finset _), a j i * |x j-z j|)
    (hb : ‖w-v‖ ≤ ∑ j ∈ S, b j i * |z j-y j|) :
    ‖w-u‖ ≤ ∑ j ∈ insert k S, join k a b j i * |x j-y j| := by
  rw [Finset.sum_insert hk, show join k a b k = a k from ite_eq_left rfl]
  rw [Finset.sum_singleton, hz] at ha
  rw [show w-u = v-u+(w-v) by abel]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ha (hb.trans_eq (Finset.sum_congr rfl ?_))
  intro j hj
  have hne : j ≠ k := by rintro rfl; contradiction
  rw [hz' j hj, join, ite_eq_right hne]

def ForMask (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (μ : ℤ → Bool)
    (W ε us : ℝ) (S : Finset (QPT1Price.coords e)) (φ : QPT1Price.coords e → Fin L → ℝ)
    (σ : QRS4C.Sec) (x y : QPT1Price.coords e → ℝ) : Prop :=
  PrefTwoG (F.P γ) (F.n γ) μ (QPRLT1.ofBox e x) (QPRLT1.ofBox e y) 0 L W ε us S φ
    (fun k => |x k - y k|) σ

theorem combineG {μ : ℤ → Bool} (hk : k ∉ S) (hz : z k = y k) (hz' : ∀ j ∈ S, z j = x j)
    (ha : ForMask F γ L e μ W ε us {k} φ σ x z)
    (hb : ForMask F γ L e μ W ε us S φ σ z y) :
    ForMask F γ L e μ W ε us (insert k S) φ σ x y := by
  obtain ⟨a,o,p,na,no,np,da,do₁,dp,ea,eo,ep,sa,so,sp⟩ := ha
  obtain ⟨b,u,q,nb,nu,nq,db,du,dq,eb,eu,eq,sb,su,sq⟩ := hb
  refine ⟨join k a b, join k o u, join k p q, ?_, ?_, ?_,
    fun i => norm_insert a b i hk hz hz' (da i) (db i),
    fun i => norm_insert o u i hk hz hz' (do₁ i) (du i),
    fun i => norm_insert p q i hk hz hz' (dp i) (dq i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i; unfold join; split <;> [apply na; apply nb]
  · intro j i; unfold join; split <;> [apply no; apply nu]
  · intro j i; unfold join; split <;> [apply np; apply nq]
  all_goals
    intro j hj
    by_cases h : j = k
    · rw [join, ite_eq_left h]
      have hh : j ∈ ({k} : Finset _) := Finset.mem_singleton.mpr h
      first | exact ea j hh | exact eo j hh | exact ep j hh |
        exact sa j hh | exact so j hh | exact sp j hh
    · rw [join, ite_eq_right h]
      have hh := (Finset.mem_insert.mp hj).resolve_left h
      first | exact eb j hh | exact eu j hh | exact eq j hh |
        exact sb j hh | exact su j hh | exact sq j hh

theorem emptyG (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (μ : ℤ → Bool) (W ε us : ℝ)
    (φ : QPT1Price.coords e → Fin L → ℝ) (σ : QRS4C.Sec) (x : QPT1Price.coords e → ℝ) :
    ForMask F γ L e μ W ε us ∅ φ σ x x := by
  have h0 : ∀ {u : Op L},
      ‖u - u‖ ≤ ∑ j ∈ (∅ : Finset (QPT1Price.coords e)), (0 : ℝ) * |x j - x j| := by
    intro u; simp only [sub_self, norm_zero, Finset.sum_empty, le_refl]
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => le_rfl,
    fun _ _ => le_rfl, fun _ => h0, fun _ => h0, fun _ => h0,
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩

theorem combine (hk : k ∉ S) (hz : z k = y k) (hz' : ∀ j ∈ S, z j = x j)
    (ha : PrefTwo F γ L e r W ε us {k} φ σ x z)
    (hb : PrefTwo F γ L e r W ε us S φ σ z y) :
    PrefTwo F γ L e r W ε us (insert k S) φ σ x y :=
  combineG (μ := QPRLT1.maskL e r) hk hz hz' ha hb

end QAPair
