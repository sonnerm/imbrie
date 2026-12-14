import imbrie.QAShellSeedBundle
import imbrie.QAShellSpend

/-! # Small changes under the physical letter weight -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX PX.PW

namespace QAShell
variable {L : ℕ} {P : Params} {Y Z : GState L} {e : I1RLDefs.LocIso (QUNear.UL L) Y Z}
    {i : Y.st.ord.idx} {t : ShellIx Y.st.aIdx} {E R D : ℝ}

/-- Data for the operator comparison, normalized at the reset grade. -/
structure Local (P : Params) (e : I1RLDefs.LocIso (QUNear.UL L) Y Z) (i : Y.st.ord.idx)
    (t : ShellIx Y.st.aIdx) (E R D : ℝ) : Prop where
  pos : 0 ≤ E
  inv : 0 ≤ R
  motion : 0 ≤ D ∧ D ≤ E
  width : ∀ k : ℕ, k ≤ 5 → R^k ≤ P.ε ^ (-((Y.st.ord.entry i).grade:ℝ)/20000)
  seedA : let g := Y.st.ord.entry i
          ‖g.op‖ ≤ |g.weight| * P.Γ^g.grade
  atomA : ∀ k ∈ t.conns, ‖(Y.st.atom k).op‖ ≤ QAGauge.bracket Y.st P.Γ k
  seedD : let g := Y.st.ord.entry i
          ‖(Z.st.ord.entry (QUNear.eoU e i)).op - g.op‖ ≤ rate P.ε g.weight (Weak.reset P Y.st i) * E
  atomD : ∀ k ∈ t.conns, (atom e k).move ≤ QAGauge.bracket Y.st (P.ε ^ (157:ℝ)) k * E
  change : variation e i * P.ε^(2*(Y.st.ord.entry i).grade) ≤ E
  energy : mass Y i * P.ε^(2*(Y.st.ord.entry i).grade) ≤ 1

theorem sum_conn (hP : P.Valid) (h4 : J4 P Y.st) (ht : t ∈ Weak.shells Y.st i) :
    (t.conns.map fun k => (Y.st.atom k).grade).sum ≤ 2 * (Y.st.ord.entry i).grade := by
  have h := PZ.grade_add_conn_sum_le hP h4 i ht
  have h' : (((t.conns.map fun k => (Y.st.atom k).grade).sum:ℕ):ℝ) ≤
      2 * (Y.st.ord.entry i).grade := by linarith
  exact_mod_cast h'

theorem Local.small (h : Tiny P.ε) (hP : P.Valid) (h4 : J4 P Y.st)
    (hB : P.B = 162) (hχ : P.χ = Birth.Stage.Cutoff.witness) (haux : P.δaux = QPConstEx.δT)
    (ht : t ∈ Weak.shells Y.st i) (hn : 1 ≤ (Y.st.ord.entry i).grade)
    (u : Local P e i t E R D) (he : E ≤ bonus P Y.st i t) :
    let g := Y.st.ord.entry i
    cost e P R D i t ≤ P.ε ^ (-(g.grade:ℝ)/20) *
      (rate P.ε (Weak.tWeight P Y.st i t) (Weak.tGrade P Y.st i t) * E) * bonus P Y.st i t := by
  intro g
  have hi := h.pos
  have hz := seed_bundle h hB e i t (Weak.reset_le_grade P Y.st hP (h4.ord i))
    (sum_conn hP h4 ht) u.pos u.seedA u.seedD
  have hb := bonus_range h i t
  have ha := pair_bound t.conns (ShellIx.conns_length t) hz
    (fun k hk => atom_letter h hB e i t k hk u.pos he (u.atomA k hk) (u.atomD k hk))
    (mul_nonneg hb.1 (by positivity)) u.pos
    ((mul_le_of_le_one_right hb.1 (pow_le_one₀ hi.le h.one)).trans (bonus_prod i t).symm.le)
  dsimp only at ha
  rw [bonus_prod] at ha
  obtain ⟨hh,hx,hy⟩ := ha
  have hw : 0 ≤ total P Y.st i t := by
    refine mul_nonneg (List.prod_nonneg ?_) (rate_pos hi _ _)
    intro x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    unfold QAGauge.bracket
    positivity
  have hm : 0 ≤ variation e i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu : 0 ≤ mass Y i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold cost price
  rw [hχ]
  refine h.spend hn u.motion.1 u.motion.2 hm hu u.inv hh.1 hh.2 hw hb.1
    (pow_le_one₀ hi.le h.one) ?_ hy u.change u.energy (fun k _ hk => u.width k hk)
    (total_le hP haux i t)
  unfold total
  exact hx.trans_eq (by ring)

end QAShell
