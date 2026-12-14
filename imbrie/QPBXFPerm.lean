import imbrie.QPBXLabDR
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Moment

/-! # QPBXFPerm · DR-PERM at filter level: the Y filter does not see the order of the kept rows

Log: `QP_BXF_log.md`.

`QPBXLabDR.drPerm` re-indexes the certificate data and the `ClassSplit` along a permutation of the
kept rows. For the Y filter `filt = ∃ d, (toCert … d).Cert K ε n` the same re-indexing works on the
`Cert` fields; the one with content is `dominance` (weights `w ∘ σ`, matrix `α (σ ·) (σ ·)`, and
`RowsExpandOn` transported along `dilB_map`, `isNorm_map`).

* `cert_reindex`: `c.Cert K ε n → (QPBXLabDR.reindex c σ).Cert K ε n`;
* **`DRPermFStmt`** (frozen: `QPBXLab.DRPermStmt` with `filt` in place of `KeptRowsDR`), **`drPermF`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset
open ImbrieModel ImbrieModel.SLRows ImbrieModel.SMRows
open MBL PX QPRun QPT2Cat QPT2Moment QPBXLabDR

namespace QPBXF

/-- **`RowsExpandOn` transported along a re-indexing of the rows.** -/
theorem rowsExpand_reindex {κ : Type*} {r m : ℕ} (σ : Fin r ≃ Fin m) (b : κ → Option (Fin m))
    (p : Fin m → Prop) {_hp : DecidablePred p} (D : Set (κ → ℝ)) (F : (κ → ℝ) → Fin m → ℝ)
    (g : Fin m → ℝ) (α : Fin m → Fin m → ℝ) (h : RowsExpandOn b (univ.filter p) D F g α) :
    RowsExpandOn (fun k => (b k).map σ.symm) (univ.filter fun i => p (σ i)) D
      (fun x i => F x (σ i)) (fun i => g (σ i)) (fun v k => α (σ v) (σ k)) := by
  intro x hx u hu hux N hN v hv
  have e := dilB_map σ b u x
  have hux' : dilB b (fun a => u (σ.symm a)) x ∈ D := by rw [← e]; exact hux
  have hv' : σ v ∈ univ.filter p := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
  have hN' : ∀ a ∈ univ.filter p, IsNorm b x a (N (σ.symm a)) := by
    intro a ha
    have ha' : σ.symm a ∈ univ.filter fun i => p (σ i) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simpa using ha
    have := (isNorm_map σ b x (σ.symm a) (N (σ.symm a))).1 (hN _ ha')
    simpa using this
  have key := h x hx (fun a => u (σ.symm a)) (fun a => hu _) hux' (fun a => N (σ.symm a)) hN'
    (σ v) hv'
  have hs : ∑ k ∈ (univ.filter fun i => p (σ i)).erase v, α (σ v) (σ k) * (|u k - 1| * N k) =
      ∑ k ∈ (univ.filter p).erase (σ v), α (σ v) k * (|u (σ.symm k) - 1| * N (σ.symm k)) := by
    refine Finset.sum_equiv σ ?_ ?_
    · intro k
      simp [Finset.mem_erase]
    · intro k _
      simp
  simp only
  rw [e, hs]
  simpa using key

/-- **The certificate checks are invariant under re-indexing the rows.** -/
theorem cert_reindex {c : CertClass} {K : Consts} {ε : ℝ} {n : ℕ} {r : ℕ} (σ : Fin r ≃ Fin c.rows)
    (h : c.Cert K ε n) : (reindex c σ).Cert K ε n := by
  have hr : r = c.rows := by simpa using Fintype.card_congr σ
  obtain ⟨w, α, hw, hα, hsum, hexp⟩ := h.dominance
  refine
    { meas_dom := h.meas_dom
      meas_row := fun i => h.meas_row (σ i)
      rows_le := ?_
      q_le := h.q_le
      groups_pos := h.groups_pos
      groups_le := h.groups_le
      coords_le := h.coords_le
      pivot_ne := ?_
      tags_le := ?_
      dim_le := ?_
      slope_ge := fun i => h.slope_ge (σ i)
      dominance := ?_ }
  · show (r : ℝ) ≤ K.V * n
    rw [hr]; exact h.rows_le
  · intro i
    obtain ⟨k, hk⟩ := h.pivot_ne (σ i)
    refine ⟨k, ?_⟩
    show (c.pivot (c.group (σ i)) k).map σ.symm = some i
    rw [hk, Option.map_some]
    exact congrArg some (σ.symm_apply_apply i)
  · show ((∑ i : Fin r, c.tag (σ i) : ℕ) : ℝ) ≤ _
    rw [Equiv.sum_comp σ c.tag]; exact h.tags_le
  · intro i
    have hd : (reindex c σ).dim i = c.dim (σ i) := by
      unfold CertClass.dim SMTypeII.dim
      simp only [reindex]
      congr 1
      refine Finset.filter_congr (fun k _ => ?_)
      exact map_eq_some_iff σ (c.pivot (c.group (σ i)) k) i
    rw [hd]; exact h.dim_le (σ i)
  · refine ⟨fun v => w (σ v), fun v k => α (σ v) (σ k), fun v => hw _, fun v k => hα _ _, ?_, ?_⟩
    · intro (v : Fin r)
      have := hsum (σ v)
      show ∑ k ∈ (univ.filter (fun k => c.group (σ k) = c.group (σ v))).erase v,
          α (σ v) (σ k) * w (σ k) ≤ K.ηJ * (c.slope (σ v) * w (σ v))
      refine le_of_eq_of_le ?_ this
      refine Finset.sum_equiv σ ?_ (fun _ _ => rfl)
      intro k
      simp [Finset.mem_erase]
    · intro j
      exact rowsExpand_reindex σ (c.pivot j) (fun i => c.group i = j) c.dom
        (fun x i => c.row i x) c.slope α (hexp j)

/-- **DR-PERM, filter form** (frozen): the Y filter of a class does not see the order of its kept
rows (`QPBXLab.DRPermStmt` with `filt` in place of `KeptRowsDR`). -/
def DRPermFStmt : Prop :=
  ∀ (T2 : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c c' : T2Class),
    c.mask = c'.mask → c.hist = c'.hist → c.piv = c'.piv → c.rows.Perm c'.rows →
      filt T2 F γ L e n c → filt T2 F γ L e n c'

/-- **DR-PERM at filter level (proved)**: re-index the certificate data along the permutation
(`QPBXLabDR.toCert_perm`) and the certificate checks (`cert_reindex`). -/
theorem drPermF : DRPermFStmt := by
  intro T F γ L e n c c' hm hh hp hperm hf
  obtain ⟨d, hd⟩ := hf
  obtain ⟨σ, hσ⟩ := exists_equiv_of_perm hperm.symm
  have hT := toCert_perm T F γ L (QuC e) (Qu e) c c' n d hm hh hp σ hσ
  refine ⟨reData σ d, ?_⟩
  rw [hT]
  exact cert_reindex (c := toCert T F γ L (QuC e) (Qu e) c n d) σ hd

end QPBXF
