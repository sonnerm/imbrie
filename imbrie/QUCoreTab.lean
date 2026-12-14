import imbrie.QCTab
import imbrie.QUP4Mat
import imbrie.QUO2aRun
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QUCoreTab · the table term of a block at two labels, for labels that do not vanish off the guard

Round of 2026-12-07 night, worker `QUCore` (`UP_BRIEF2.md`). Log: `QU_CORE_log.md`.

The remainder form of the core rows is the second reviewer's `QCRem` (`CoreDat`, `Lam`, `PsiRt`,
`FrozenCorePsiStmt`, `SensPsiStmt`, `lateCoreBox_of_psi`), with `QCTab` for the canonical table
(`QCTab.canonTab_diag`, `lam_eq_eig`, `feR_eq_lam_add`, `psi_eq_rest`). `QCTab`'s two results ask the row's
labels to restrict on the block to `(za, ctxOut yc)`: the context of a label must VANISH off the guard `S` of
the core (`ctxOut` pads with `0`). A row label is `labL` of a subset of the row's box, which is larger than the
guard, so that hypothesis fails for every label with an up spin in the box off the guard (log F2). This file
gives the form for arbitrary labels:

* `tabΛ Q A u v`: the read of the canonical table `canonTab Q A` at two labels; `tabΛ_eq_eig`;
  `tabΛ_eq_eigenvalues` (equal contexts, Hermitian slice: `λ_u − λ_v` of that slice, DR §10's `F_B^birth`);
* **`slice_eq_of_supp`**: a matrix supported on a set `S' ⊇ Q` has the same slice at two contexts that agree
  on `S'` (the slice does not read the context off the support); `labels_symm_in`;
* **`tabΛ_eq_lam`**: for `K` supported on `S'`, `Q ⊆ S' ⊆ S`, and two labels that agree on `S' ∖ Q`,
  `tabΛ Q K u v = lam K Q S (u|_{S∖Q}) (u|_Q) − lam K Q S (u|_{S∖Q}) (v|_Q)`: the form of `QCRem.Lam`;
* `datOf b u v : QCRem.CoreDat L` (the datum of a birth index and two labels: context = `u` on `S ∖ B`,
  labels = the inside parts of `u`, `v` on `B`), `CoreSel` (the row's core: one birth index per row),
  `CdOf sel : QCRem.CoreFam`.

**Which birth is the row's core** (log §2): the least-tag genuinely changed core of the register at the row's
clock (DR §9): a birth of `QUGCaRoot.bix` that no later birth meets. Where the births of the local history
are nested it is the LAST birth whose block contains the changed sites. With two changed cores no single
block contains all changed sites; the datum is still ONE birth (the changed core of least tag), `za`, `zb`
are the restrictions of the labels to its block, and the labels must agree on its support off its block
(`huv` of `tabΛ_eq_lam`; DR (9.1)). The table terms of the other changed cores are then part of the remainder
`Ψ`: not blind, bounded by distance.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RS QUO2aRun

namespace QUCore

variable {L : ℕ}

/-- **The table term at two labels**: the difference of the diagonal entries of the canonical table of
`A` on the block `Q`. -/
def tabΛ (Q : Finset (Fin L)) (A : Op L) (u v : Config L) : ℝ :=
  (canonTab Q A u u).re - (canonTab Q A v v).re

theorem tabΛ_eq_eig (Q : Finset (Fin L)) (A : Op L) (u v : Config L) :
    tabΛ Q A u v =
      QUGaugeBorel.eig (BHFibers.slice Q A (BHFibers.labels Q u).2) (BHFibers.labels Q u).1 -
        QUGaugeBorel.eig (BHFibers.slice Q A (BHFibers.labels Q v).2) (BHFibers.labels Q v).1 := by
  unfold tabΛ
  simp only [QCTab.canonTab_diag, Complex.ofReal_re]

/-- **With equal contexts and a Hermitian slice, the table term is the eigenvalue difference of that
slice at the two inside labels** (DR §10's `F_B^birth`). -/
theorem tabΛ_eq_eigenvalues (Q : Finset (Fin L)) (A : Op L) (u v : Config L)
    (hctx : (BHFibers.labels Q u).2 = (BHFibers.labels Q v).2)
    (hA : (BHFibers.slice Q A (BHFibers.labels Q u).2).IsHermitian) :
    tabΛ Q A u v = hA.eigenvalues (BHFibers.labels Q u).1 - hA.eigenvalues (BHFibers.labels Q v).1 := by
  rw [tabΛ_eq_eig, ← hctx, QUGaugeBorel.eig_of hA]

/-- Labels that agree off the block have the same context. -/
theorem ctx_eq_of_agree (Q : Finset (Fin L)) {u v : Config L} (h : ∀ i, i ∉ Q → u i = v i) :
    (BHFibers.labels Q u).2 = (BHFibers.labels Q v).2 := by
  funext i
  exact h i.1 i.2

/-- The inside coordinates of `(labels Q).symm (i, e)`. -/
theorem labels_symm_in (Q : Finset (Fin L)) {d : Fin L} (hd : d ∈ Q) (i : BHFibers.Inside Q)
    (e : BHFibers.Outside Q) : ((BHFibers.labels Q).symm (i, e)) d = i ⟨d, hd⟩ := by
  have h : BHFibers.labels Q ((BHFibers.labels Q).symm (i, e)) = (i, e) := Equiv.apply_symm_apply _ _
  exact congrArg (fun p => p.1 ⟨d, hd⟩) h

/-- **The slice of a matrix does not read the context off its support**: if `A` is supported on `S ⊇ Q`
and two contexts of `Q` agree on `S`, the slices are equal. -/
theorem slice_eq_of_supp {Q S : Finset (Fin L)} {A : Op L} (hA : MFI.SupportedOn S A) (hQS : Q ⊆ S)
    {e e' : BHFibers.Outside Q} (he : ∀ i : {i : Fin L // i ∉ Q}, i.1 ∈ S → e i = e' i) :
    BHFibers.slice Q A e = BHFibers.slice Q A e' := by
  have hE := CrowdedRun.entries_of_support hA
  ext i j
  show A ((BHFibers.labels Q).symm (i, e)) ((BHFibers.labels Q).symm (j, e)) =
    A ((BHFibers.labels Q).symm (i, e')) ((BHFibers.labels Q).symm (j, e'))
  set s := (BHFibers.labels Q).symm (i, e) with hs
  set t := (BHFibers.labels Q).symm (j, e) with ht
  set s' := (BHFibers.labels Q).symm (i, e') with hs'
  set t' := (BHFibers.labels Q).symm (j, e') with ht'
  have hst : ∀ k ∉ S, s k = t k := by
    intro k hk
    have hkQ : k ∉ Q := fun h => hk (hQS h)
    rw [hs, ht, QUP4Mat.labels_symm_out Q hkQ, QUP4Mat.labels_symm_out Q hkQ]
  have h1 : MBL.splice S s s' = s' := by
    funext k
    unfold MBL.splice
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk]
      by_cases hkQ : k ∈ Q
      · rw [hs, hs', labels_symm_in Q hkQ, labels_symm_in Q hkQ]
      · rw [hs, hs', QUP4Mat.labels_symm_out Q hkQ, QUP4Mat.labels_symm_out Q hkQ]
        exact he ⟨k, hkQ⟩ hk
    · rw [ite_eq_right hk]
  have h2 : MBL.splice S t s' = t' := by
    funext k
    unfold MBL.splice
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk]
      by_cases hkQ : k ∈ Q
      · rw [ht, ht', labels_symm_in Q hkQ, labels_symm_in Q hkQ]
      · rw [ht, ht', QUP4Mat.labels_symm_out Q hkQ, QUP4Mat.labels_symm_out Q hkQ]
        exact he ⟨k, hkQ⟩ hk
    · rw [ite_eq_right hk]
      have hkQ : k ∉ Q := fun h => hk (hQS h)
      rw [hs', ht', QUP4Mat.labels_symm_out Q hkQ, QUP4Mat.labels_symm_out Q hkQ]
  have h := hE.splice s t hst s'
  rw [h1, h2] at h
  exact h.symm

/-- **The table term is the eigenvalue difference at the padded context** (the form of `QCRem.Lam`), for
a matrix supported on `S'`, `Q ⊆ S' ⊆ S`, and labels that agree on `S' ∖ Q`. -/
theorem tabΛ_eq_lam {Q S S' : Finset (Fin L)} {K : Op L} (hK : MFI.SupportedOn S' K) (hQ : Q ⊆ S')
    (hS : S' ⊆ S) {u v : Config L} (huv : ∀ i ∈ S', i ∉ Q → u i = v i) :
    tabΛ Q K u v =
      I1WRun.lam K Q S (I1FEmb.rs (S \ Q) u) (BHFibers.labels Q u).1 -
        I1WRun.lam K Q S (I1FEmb.rs (S \ Q) u) (BHFibers.labels Q v).1 := by
  have hu : ∀ i : {i : Fin L // i ∉ Q}, i.1 ∈ S' →
      (BHFibers.labels Q u).2 i = I1WRun.ctxOut Q S (I1FEmb.rs (S \ Q) u) i := by
    intro i hi
    have hmem : i.1 ∈ S \ Q := Finset.mem_sdiff.2 ⟨hS hi, i.2⟩
    show u i.1 = I1WRun.ctxOut Q S (I1FEmb.rs (S \ Q) u) i
    unfold I1WRun.ctxOut
    rw [dite_eq_left hmem]
    rfl
  have hv : ∀ i : {i : Fin L // i ∉ Q}, i.1 ∈ S' →
      (BHFibers.labels Q v).2 i = I1WRun.ctxOut Q S (I1FEmb.rs (S \ Q) u) i := by
    intro i hi
    rw [← hu i hi]
    exact (huv i.1 hi i.2).symm
  rw [tabΛ_eq_eig, slice_eq_of_supp hK hQ hu, slice_eq_of_supp hK hQ hv, QCTab.lam_eq_eig]

/-! ## The core datum of a row -/

/-- **The core datum of a birth index and two labels**: context = `u` on `S ∖ B`, labels = the inside
parts of `u`, `v` on `B`. -/
def datOf (b : QUO2aRun.Bix) (u v : Config L) : QCRem.CoreDat L where
  k := b.1
  q := b.2
  yc := I1FEmb.rs (clip L b.2.2.2 \ clip L b.2.2.1) u
  za := (BHFibers.labels (clip L b.2.2.1) u).1
  zb := (BHFibers.labels (clip L b.2.2.1) v).1

end QUCore

namespace QUCore
open QPRLT1 QPRLK

/-- **The row's core**: one birth index per row (P8's choice). -/
abbrev CoreSel := (L : ℕ) → CD.Key → ℕ → RowKey'' → QUO2aRun.Bix

/-- **The core family of a selection**: the datum of the selected birth at the row's two labels. -/
def CdOf (sel : CoreSel) : QCRem.CoreFam := fun L e n r =>
  datOf (sel L e n r) (labL r.1.2.2.1) (labL r.1.2.2.2)

end QUCore
