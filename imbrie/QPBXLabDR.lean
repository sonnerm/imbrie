import imbrie.QPBXLabAsm
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Moment
import imbrie.QPDRCert
import imbrie.QPDRSplit

/-! # QPBXLabDR · DR-PERM: DR's certificate property does not see the order of the kept rows

`drPerm : QPBXLab.DRPermStmt`. A permutation `σ` of the kept rows re-indexes the certificate data
(`CertData`), the `CertClass` `toCert` (`CertClass.reindex`), and the `ClassSplit`; every conjunct of
`QPDR.KeptRowsDR` is invariant. `Dom` and `frun` read only `mask`, `hist`, `piv`; `rowVal` reads only
the row itself. -/

set_option autoImplicit false

noncomputable section
open Finset
open ImbrieModel ImbrieModel.SLRows ImbrieModel.SMRows
open MBL PX QPRun QPT2Cat QPT2Moment QPDR QPDR.CertSplit

namespace QPBXLabDR

/-- The class with its rows re-indexed along `σ`. -/
def reindex (c : CertClass) {r : ℕ} (σ : Fin r ≃ Fin c.rows) : CertClass where
  coords := c.coords
  dom := c.dom
  rows := r
  row i := c.row (σ i)
  q := c.q
  groups := c.groups
  group i := c.group (σ i)
  pivot j k := (c.pivot j k).map σ.symm
  slope i := c.slope (σ i)
  tag i := c.tag (σ i)

theorem map_eq_some_iff {n r : ℕ} (σ : Fin r ≃ Fin n) (o : Option (Fin n)) (v : Fin r) :
    o.map σ.symm = some v ↔ o = some (σ v) := by
  cases o <;> simp [Equiv.symm_apply_eq]

theorem dilB_map {κ : Type*} {n r : ℕ} (σ : Fin r ≃ Fin n) (b : κ → Option (Fin n)) (u : Fin r → ℝ)
    (x : κ → ℝ) :
    dilB (fun k => (b k).map σ.symm) u x = dilB b (fun v => u (σ.symm v)) x := by
  funext k
  unfold dilB
  cases hb : b k <;> simp [hb]

theorem isNorm_map {κ : Type*} {n r : ℕ} (σ : Fin r ≃ Fin n) (b : κ → Option (Fin n))
    (x : κ → ℝ) (v : Fin r) (N : ℝ) :
    IsNorm (fun k => (b k).map σ.symm) x v N ↔ IsNorm b x (σ v) N := by
  unfold IsNorm
  simp only [map_eq_some_iff]

theorem piv_map {κ : Type*} {n r : ℕ} (σ : Fin r ≃ Fin n) [Fintype κ] [DecidableEq κ]
    (b : κ → Option (Fin n)) :
    piv (fun k => (b k).map σ.symm) = piv b := by
  ext k
  simp [piv]

theorem blk_map {κ : Type*} {n r : ℕ} (σ : Fin r ≃ Fin n) [Fintype κ] [DecidableEq κ]
    (b : κ → Option (Fin n)) (β : Fin n → κ → ℝ) (v k : Fin r) :
    blk (fun c => (b c).map σ.symm) (fun a c => β (σ a) c) v k = blk b β (σ v) (σ k) := by
  unfold blk
  simp only [map_eq_some_iff]

theorem classSplit_reindex {c : CertClass} {K : Consts} {r : ℕ} (σ : Fin r ≃ Fin c.rows)
    (s : ClassSplit c K) : Nonempty (ClassSplit (reindex c σ) K) := by
  refine ⟨{
    A := s.A
    hD := s.hD
    Λ := fun v => s.Λ (σ v)
    g' := fun v => s.g' (σ v)
    β := fun v => s.β (σ v)
    w := fun v => s.w (σ v)
    hblk := ?_
    hom := ?_
    gap := ?_
    β_nonneg := fun v k => s.β_nonneg _ _
    lip := ?_
    slope_le := ?_
    w_pos := fun v => s.w_pos _
    weights := ?_ }⟩
  · intro j k i h
    have h' : c.pivot j k = some (σ i) := (map_eq_some_iff σ _ i).1 h
    have := s.hblk j k _ h'
    show c.group (σ i) = j
    exact this
  · intro (v : Fin r) x hx u hu hux
    have e := dilB_map σ (c.pivot (c.group (σ v))) u x
    have hux' : dilB (c.pivot (c.group (σ v))) (fun a => u (σ.symm a)) x ∈ c.dom := by
      rw [← e]; exact hux
    have := s.hom (σ v) x hx (fun a => u (σ.symm a)) (fun a => hu _) hux'
    show s.Λ (σ v) (dilB (fun k => (c.pivot (c.group (σ v)) k).map σ.symm) u x) = u v * s.Λ (σ v) x
    rw [e, this, Equiv.symm_apply_apply]
  · intro v x hx N hN
    exact s.gap (σ v) x hx N ((isNorm_map σ _ x v N).1 hN)
  · intro (v : Fin r)
    have := s.lip (σ v)
    show RadLip (Prod s.A) (piv (fun k => (c.pivot (c.group (σ v)) k).map σ.symm))
      (fun x => c.row (σ v) x - s.Λ (σ v) x) (s.β (σ v))
    rw [piv_map]; exact this
  · intro (v : Fin r)
    have := s.slope_le (σ v)
    show c.slope (σ v) ≤ s.g' (σ v) -
      blk (fun k => (c.pivot (c.group (σ v)) k).map σ.symm) (fun a c => s.β (σ a) c) v v
    rw [blk_map]; exact this
  · intro (v : Fin r)
    have := s.weights (σ v)
    show ∑ k ∈ (univ.filter (fun k => c.group (σ k) = c.group (σ v))).erase v,
        blk (fun k => (c.pivot (c.group (σ v)) k).map σ.symm) (fun a c => s.β (σ a) c) v k *
          s.w (σ k) ≤ K.ηJ * (c.slope (σ v) * s.w (σ v))
    simp only [blk_map]
    refine le_of_eq_of_le ?_ this
    refine Finset.sum_equiv σ ?_ (fun _ _ => rfl)
    intro k
    simp [Finset.mem_erase]

/-- Re-indexing the certificate data along `σ`. -/
def reData {S : Finset ℤ} {n r : ℕ} (σ : Fin r ≃ Fin n) (d : CertData S n) : CertData S r where
  groups := d.groups
  group i := d.group (σ i)
  pivot j k := (d.pivot j k).map σ.symm
  slope i := d.slope (σ i)
  tag i := d.tag (σ i)

theorem toCert_perm (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c c' : T2Class)
    (n : ℕ) (d : CertData S c.rows.length) (hm : c.mask = c'.mask) (hh : c.hist = c'.hist)
    (hp : c.piv = c'.piv) (σ : Fin c'.rows.length ≃ Fin c.rows.length)
    (hσ : ∀ i, c'.rows.get i = c.rows.get (σ i)) :
    toCert T F γ L S Q c' n (reData σ d) = reindex (toCert T F γ L S Q c n d) σ := by
  obtain ⟨m, h, r, p⟩ := c
  obtain ⟨m', h', r', p'⟩ := c'
  simp only at hm hh hp
  subst hm hh hp
  simp only at hσ
  unfold toCert reindex
  congr 1
  funext i x
  simp only [hσ]
  rfl

theorem exists_equiv_of_perm {α : Type*} [DecidableEq α] {l l' : List α} (h : l'.Perm l) :
    ∃ σ : Fin l'.length ≃ Fin l.length, ∀ i, l'.get i = l.get (σ i) := by
  refine ⟨⟨h.idxBij, h.symm.idxBij, h.idxBij_rightInverse_idxBij_symm,
    h.idxBij_leftInverse_idxBij_symm⟩, fun i => ?_⟩
  exact (h.getElem_idxBij_eq_getElem i).symm

theorem drPerm : QPBXLab.DRPermStmt := by
  intro T F γ L e n c c' hm hh hp hperm ⟨d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨s⟩⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_of_perm hperm.symm
  have hlen : c'.rows.length = c.rows.length := hperm.length_eq.symm
  have hT := toCert_perm T F γ L (QuC e) (Qu e) c c' n d hm hh hp σ hσ
  have hs := classSplit_reindex σ s
  refine ⟨reData σ d, ?_, ?_, ?_, h4, h5, h6, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT]; exact h1
  · rw [hT]; exact fun i => h2 (σ i)
  · have h3' : (c.rows.length : ℝ) ≤ (kOf T F γ).V * n := h3
    show ((c'.rows.length : ℕ) : ℝ) ≤ _
    rw [hlen]; exact h3'
  · intro i
    obtain ⟨k, hk⟩ := h7 (σ i)
    refine ⟨k, ?_⟩
    show (d.pivot (d.group (σ i)) k).map σ.symm = some i
    rw [hk]; simp
  · show ((∑ i : Fin c'.rows.length, d.tag (σ i) : ℕ) : ℝ) ≤ _
    rw [Equiv.sum_comp σ d.tag]; exact h8
  · intro i
    have hd : (toCert T F γ L (QuC e) (Qu e) c' n (reData σ d)).dim i =
        (toCert T F γ L (QuC e) (Qu e) c n d).dim (σ i) := by
      unfold CertClass.dim SMTypeII.dim
      simp only [toCert, reData]
      congr 1
      refine Finset.filter_congr (fun k _ => ?_)
      exact map_eq_some_iff σ (d.pivot (d.group (σ i)) k) i
    rw [hd]; exact h9 (σ i)
  · exact fun i => h10 (σ i)
  · rw [hT]; exact hs

end QPBXLabDR
