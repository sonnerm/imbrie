import imbrie.I1QOver

/-! # I1QNat · the roster part of the weak pass is natural under renaming (stage Q-2)

Round `i1c`, worker Z3. Log `I1Q_log.md` §Q-2.

For two states `W`, `W'` on one partition related field by field (`I1QOver.RIsoO`), and parameters
`P`, `P'` that agree on the numbers the roster reads (`SameMeta`: `s`, `a`, `C_ph`, `K_sh`, `C_res`,
`β`, `k_c`, `δ_aux`; not `χ`, `ε`, `κ`, `B`, `C_ref`, `C_invt`, `rq`, which enter values only), every
sample-free test of the PX weak pass (`PXWeak.lean`) is carried by the renaming:

* W1 selection (`sel_iff`), W2 physical length (`isLongPhys_iff`), W2ᶜ crowding and the paid grade
  (`crowded_iff`, `reset_eq`);
* W5 the shell index set `𝒯(g)` (`shells_iff`, through the PV frame: only the principal's ends `lo`,
  `hi`, the atoms' bookings and positivity are read; `ShellIx` renamed by `smap`), shell grade, weight,
  booking (`tGrade_eq`, `tWeight_eq`, `tBook_eq`), W6 the length screen (`accepted_iff`, `acc_iff`);
* W8 layers and bases (`layer_eq`, `base_eq`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1QNat

open PX PX.PW I1QOver

variable {L : ℕ}

/-! ## Parameters -/

/-- **The parameters the roster of the pass reads** agree. -/
structure SameMeta (P P' : Params) : Prop where
  s : P'.s = P.s
  a : P'.a = P.a
  Cph : P'.Cph = P.Cph
  Ksh : P'.Ksh = P.Ksh
  Cres : P'.Cres = P.Cres
  β : P'.β = P.β
  kc : P'.kc = P.kc
  δaux : P'.δaux = P.δaux

theorem SameMeta.refl (P : Params) : SameMeta P P := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameMeta.ashell {P P' : Params} (hm : SameMeta P P') (k : ℕ) :
    P'.ashell k = P.ashell k := by
  unfold Params.ashell
  rw [hm.kc, hm.β, hm.a]

theorem SameMeta.b {P P' : Params} (hm : SameMeta P P') (k : ℕ) : P'.b k = P.b k := by
  unfold Params.b
  rw [hm.a]

/-! ## Atoms -/

/-- Kinds with erased budgets determine positivity, grade and weight. -/
theorem atom_meta {n : ℕ} {d d' : Atom L n} (h : I1ZDefs.eraseρ d'.kind = I1ZDefs.eraseρ d.kind) :
    (d'.IsPos ↔ d.IsPos) ∧ d'.grade = d.grade ∧ d'.weight = d.weight := by
  obtain ⟨op, k, b⟩ := d
  obtain ⟨op', k', b'⟩ := d'
  cases k <;> cases k' <;> simp_all [I1ZDefs.eraseρ, Atom.IsPos, Atom.grade, Atom.weight]

/-! ## Renaming the shells -/

/-- Shell indices renamed along a map of atoms. -/
def smap {ι ι' : Type} (f : ι → ι') : ShellIx ι → ShellIx ι'
  | .base => .base
  | .oneL l j => .oneL l (f j)
  | .oneR r j => .oneR r (f j)
  | .mixD l r j => .mixD l r (f j)
  | .mixBC l r j k => .mixBC l r (f j) (f k)
  | .mixBE l r j k => .mixBE l r (f j) (f k)

theorem smap_smap {ι ι' ι'' : Type} (f : ι → ι') (g : ι' → ι'') (t : ShellIx ι) :
    smap g (smap f t) = smap (fun j => g (f j)) t := by
  cases t <;> rfl

theorem smap_id {ι : Type} (t : ShellIx ι) : smap (fun j => j) t = t := by
  cases t <;> rfl

/-- Shell indices renamed along an equivalence of atoms. -/
def smapEquiv {ι ι' : Type} (e : ι ≃ ι') : ShellIx ι ≃ ShellIx ι' where
  toFun := smap e
  invFun := smap e.symm
  left_inv t := by rw [smap_smap]; simp only [Equiv.symm_apply_apply]; exact smap_id t
  right_inv t := by rw [smap_smap]; simp only [Equiv.apply_symm_apply]; exact smap_id t

theorem conns_smap {ι ι' : Type} (f : ι → ι') (t : ShellIx ι) :
    (smap f t).conns = t.conns.map f := by
  cases t <;> rfl

/-- Membership in the admissible shell indices, constructor by constructor. -/
def AdmP {n : ℕ} {σ ι : Type} (F : PV.Frame n σ ι) (conn : Finset ι) : ShellIx ι → Prop
  | .base => True
  | .oneL l j => (l < F.p ∧ j ∈ conn) ∧ ∃ i ∈ (F.atom j).sup, i.val + l + 1 = F.p
  | .oneR r j => (r < n - 1 - F.q ∧ j ∈ conn) ∧ ∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1
  | .mixD l r j => (l < F.p ∧ r < n - 1 - F.q ∧ j ∈ conn) ∧
      (∃ i ∈ (F.atom j).sup, i.val + l + 1 = F.p) ∧ ∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1
  | .mixBC l r j k => (l < F.p ∧ r < n - 1 - F.q ∧ j ∈ conn ∧ k ∈ conn) ∧
      (∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1) ∧ ∃ i ∈ (F.atom k).sup, i.val + l + 1 = F.p
  | .mixBE l r j k => (l < F.p ∧ r < n - 1 - F.q ∧ j ∈ conn ∧ k ∈ conn) ∧
      (∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1) ∧ ∃ i ∈ (F.atom k).sup, i.val + l + 1 = F.p

theorem mem_admissible {n : ℕ} {σ ι : Type} [Fintype ι] (F : PV.Frame n σ ι)
    (conn : Finset ι) (t : ShellIx ι) : t ∈ ShellIx.admissible F conn ↔ AdmP F conn t := by
  cases t <;> simp only [ShellIx.admissible, Finset.singleton_union, Finset.insert_union,
    Finset.union_assoc, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, reduceCtorEq, ShellIx.oneL.injEq, ShellIx.oneR.injEq,
    ShellIx.mixD.injEq, ShellIx.mixBC.injEq, ShellIx.mixBE.injEq, Prod.exists, ↓existsAndEq,
    and_true, exists_eq_right_right, exists_eq_right, and_false, exists_false, or_self, or_false,
    false_or, AdmP]

/-! ## The renaming, in the form `simp` leaves the projections in -/

section Fields
variable {Pt : Partition L} {W W' : GOver L Pt}

theorem k' (e : RIsoO W W') : W'.sv.k = W.sv.k := e.k
theorem abook' (e : RIsoO W W') (j : W.gs.st.aIdx) : (W'.sv.atom (e.ea j)).book = (W.sv.atom j).book := e.abook j
theorem ogr' (e : RIsoO W W') (i : W.gs.st.ord.idx) : (W'.sv.ord.entry (e.eo i)).grade = (W.sv.ord.entry i).grade :=
  e.ogr i
theorem oan' (e : RIsoO W W') (i : W.gs.st.ord.idx) : (W'.sv.ord.entry (e.eo i)).anchor = (W.sv.ord.entry i).anchor :=
  e.oan i
theorem owt' (e : RIsoO W W') (i : W.gs.st.ord.idx) : (W'.sv.ord.entry (e.eo i)).weight = (W.sv.ord.entry i).weight :=
  e.owt i
theorem obk' (e : RIsoO W W') (i : W.gs.st.ord.idx) : (W'.sv.ord.entry (e.eo i)).book = (W.sv.ord.entry i).book :=
  e.obk i

end Fields

/-! ## W1, W2, W2ᶜ: selection, physical length, crowding, the paid grade -/

theorem mem_sel_iff' (P : Params) (X : State L) (i : X.ord.idx) :
    i ∈ Weak.sel P X ↔ (Weak.selSet P X).Finite ∧ i ∈ Weak.selSet P X := by
  unfold Weak.sel
  split_ifs with h
  · simp [h]
  · simp [h]

section Tests
variable {Pt : Partition L} {P P' : Params} {W W' : GOver L Pt}

theorem selSet_iff (e : RIsoO W W') (hm : SameMeta P P') (i : W.gs.st.ord.idx) :
    e.eo i ∈ Weak.selSet P' W'.gs.st ↔ i ∈ Weak.selSet P W.gs.st := by
  simp only [Weak.selSet, Set.mem_ofPred_eq, hm.b, hm.a, ogr' e, k' e]

theorem selSet_eq (e : RIsoO W W') (hm : SameMeta P P') : Weak.selSet P' W'.gs.st = e.eo '' Weak.selSet P W.gs.st := by
  ext i'
  obtain ⟨i, rfl⟩ := e.eo.surjective i'
  rw [selSet_iff e hm, Set.mem_image]
  constructor
  · intro h
    exact ⟨i, h, rfl⟩
  · rintro ⟨j, hj, hji⟩
    rw [← e.eo.injective hji]
    exact hj

/-- **W1 is carried.** -/
theorem sel_iff (e : RIsoO W W') (hm : SameMeta P P') (i : W.gs.st.ord.idx) :
    e.eo i ∈ Weak.sel P' W'.gs.st ↔ i ∈ Weak.sel P W.gs.st := by
  rw [mem_sel_iff', mem_sel_iff', selSet_iff e hm, selSet_eq e hm,
    Set.finite_image_iff e.eo.injective.injOn]

/-- **W2 is carried.** -/
theorem isLongPhys_iff (e : RIsoO W W') (hm : SameMeta P P') (i : W.gs.st.ord.idx) :
    Weak.IsLongPhys P' W'.gs.st (e.eo i) ↔ Weak.IsLongPhys P W.gs.st i := by
  simp only [Weak.IsLongPhys, hm.Cph, ogr' e, obk' e]

/-- **W2ᶜ crowding is carried.** -/
theorem crowded_iff (e : RIsoO W W') (hm : SameMeta P P') (i : W.gs.st.ord.idx) :
    Weak.Crowded P' W'.gs.st (e.eo i) ↔ Weak.Crowded P W.gs.st i := by
  simp only [Weak.Crowded, hm.kc, hm.s, hm.β, k' e, ogr' e, obk' e]

/-- **The paid grade is carried.** -/
theorem reset_eq (e : RIsoO W W') (hm : SameMeta P P') (i : W.gs.st.ord.idx) :
    Weak.reset P' W'.gs.st (e.eo i) = Weak.reset P W.gs.st i := by
  have hc := crowded_iff e hm i
  unfold Weak.reset
  by_cases h : Weak.Crowded P W.gs.st i
  · have h' : Weak.Crowded P' W'.gs.st (e.eo i) := hc.2 h
    simp only [h, h', ↓reduceIte, hm.s, hm.ashell, k' e, obk' e]
  · have h' : ¬ Weak.Crowded P' W'.gs.st (e.eo i) := fun h'' => h (hc.1 h'')
    simp only [h, h', ↓reduceIte, ogr' e]

end Tests

/-! ## W5, W6: shells -/

section Shells
variable {Pt : Partition L} {P P' : Params} {W W' : GOver L Pt}

theorem frame_p (e : RIsoO W W') (i : W.gs.st.ord.idx) :
    (Weak.frame W'.gs.st (e.eo i)).p = (Weak.frame W.gs.st i).p := by
  simp only [Weak.frame, State.pvFrame, obk' e]

theorem frame_q (e : RIsoO W W') (i : W.gs.st.ord.idx) :
    (Weak.frame W'.gs.st (e.eo i)).q = (Weak.frame W.gs.st i).q := by
  simp only [Weak.frame, State.pvFrame, obk' e]

theorem frame_sup (e : RIsoO W W') (i : W.gs.st.ord.idx) (j : W.gs.st.aIdx) :
    ((Weak.frame W'.gs.st (e.eo i)).atom (e.ea j)).sup = ((Weak.frame W.gs.st i).atom j).sup :=
  e.abook j

theorem frame_P (e : RIsoO W W') (i : W.gs.st.ord.idx) :
    (Weak.frame W'.gs.st (e.eo i)).P = (Weak.frame W.gs.st i).P := by
  simp only [PV.Frame.P, PV.Frame.win, frame_p e i, frame_q e i]

theorem conn_iff (e : RIsoO W W') (i : W.gs.st.ord.idx) (j : W.gs.st.aIdx) :
    e.ea j ∈ Weak.conn W'.gs.st (e.eo i) ↔ j ∈ Weak.conn W.gs.st i := by
  unfold Weak.conn PV.Frame.conn
  rw [Finset.mem_filter, Finset.mem_filter, frame_P e i, frame_sup e i j]
  have hp := (atom_meta (e.akind j)).1
  simp only [Finset.mem_univ, true_and, State.posSet, Set.mem_ofPred_eq]
  rw [hp]

/-- **W5: the shell index set is carried** (renamed along the atoms). -/
theorem shells_iff (e : RIsoO W W') (i : W.gs.st.ord.idx) (t : ShellIx W.gs.st.aIdx) :
    smap e.ea t ∈ Weak.shells W'.gs.st (e.eo i) ↔ t ∈ Weak.shells W.gs.st i := by
  unfold Weak.shells
  rw [mem_admissible, mem_admissible]
  cases t <;> simp only [smap, AdmP, frame_p e i, frame_q e i, frame_sup e i, conn_iff e i]

theorem tGrade_eq (e : RIsoO W W') (hm : SameMeta P P') (i : W.gs.st.ord.idx) (t : ShellIx W.gs.st.aIdx) :
    Weak.tGrade P' W'.gs.st (e.eo i) (smap e.ea t) = Weak.tGrade P W.gs.st i t := by
  unfold Weak.tGrade
  rw [reset_eq e hm i, conns_smap, List.map_map]
  congr 2
  exact List.map_congr_left fun j _ => (atom_meta (e.akind j)).2.1

theorem tWeight_eq (e : RIsoO W W') (hm : SameMeta P P') (i : W.gs.st.ord.idx) (t : ShellIx W.gs.st.aIdx) :
    Weak.tWeight P' W'.gs.st (e.eo i) (smap e.ea t) = Weak.tWeight P W.gs.st i t := by
  unfold Weak.tWeight
  rw [reset_eq e hm i, hm.Ksh, hm.δaux, e.ogr, e.owt, conns_smap, List.map_map]
  congr 2
  exact List.map_congr_left fun j _ => (atom_meta (e.akind j)).2.2

theorem tBook_eq (e : RIsoO W W') (i : W.gs.st.ord.idx) (t : ShellIx W.gs.st.aIdx) :
    Weak.tBook W'.gs.st (e.eo i) (smap e.ea t) = Weak.tBook W.gs.st i t := by
  unfold Weak.tBook
  rw [e.obk, conns_smap, List.map_map]
  congr 2
  exact List.map_congr_left fun j _ => e.abook j

/-- **W6: the length screen is carried.** -/
theorem accepted_iff (e : RIsoO W W') (hm : SameMeta P P') (i : W.gs.st.ord.idx) (t : ShellIx W.gs.st.aIdx) :
    Weak.Accepted P' W'.gs.st (e.eo i) (smap e.ea t) ↔ Weak.Accepted P W.gs.st i t := by
  unfold Weak.Accepted
  rw [tBook_eq e i t, tGrade_eq e hm i t, hm.Cph]

theorem acc_iff (e : RIsoO W W') (hm : SameMeta P P') (i : W.gs.st.ord.idx) (t : ShellIx W.gs.st.aIdx) :
    smap e.ea t ∈ Weak.acc P' W'.gs.st (e.eo i) ↔ t ∈ Weak.acc P W.gs.st i := by
  unfold Weak.acc
  rw [Finset.mem_filter, Finset.mem_filter, shells_iff e i t, accepted_iff e hm i t]

end Shells

/-! ## W8: layers and bases -/

section Base
variable {Pt : Partition L} {W W' : GOver L Pt}

theorem layer_eq (e : RIsoO W W') (K : Finset (Fin Pt.n)) : Weak.layer W'.gs.st K = Weak.layer W.gs.st K := by
  unfold Weak.layer
  congr 1
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j', ⟨hp, hn⟩, hc⟩
    obtain ⟨j, rfl⟩ := e.ea.surjective j'
    refine ⟨j, ⟨(atom_meta (e.akind j)).1.1 hp, ?_⟩, ?_⟩
    · rw [abook' e] at hn
      exact hn
    · rw [abook' e] at hc
      exact hc
  · rintro ⟨j, ⟨hp, hn⟩, hc⟩
    refine ⟨e.ea j, ⟨(atom_meta (e.akind j)).1.2 hp, ?_⟩, ?_⟩
    · rw [abook' e]
      exact hn
    · rw [abook' e]
      exact hc

/-- **W8: the base is carried.** -/
theorem base_eq (e : RIsoO W W') (i : W.gs.st.ord.idx) : Weak.base W'.gs.st (e.eo i) = Weak.base W.gs.st i := by
  unfold Weak.base
  rw [layer_eq e, layer_eq e, e.obk]

end Base

end I1QNat
