import imbrie.PXState

/-! # PX · transfer of `PV`'s cells-as-sites model to `Op L` (spec 11.11; decision D1)

`PV.Frame` works on `PV.Cfg n σ = Fin n → σ` with one label type `σ` for all cells. The cells of
a `Partition L` have unequal sizes. **Choice: padding with `σ := Config L`.** The label of cell
`j` is a whole configuration of which only the sites of cell `j` are read (`dec`); the other
sites of a cell label are *padding*.

* `dec : Cfg → Config L`, `dec c i = c (cellOf i) i` (read each site from its own cell).
* `enc : Config L → Cfg`, `enc u j = u` on cell `j`, `0` on the padding. `dec (enc u) = u`.
* `lift W`: the operator `W ⊗ 1_padding` on `Cfg` (entries `W (dec c) (dec c')` when `c, c'`
  have the same padding, else `0`). `pull X u v = X (enc u) (enc v)`. `pull (lift W) = W`.
* `atomOf d`: the PV atom with support `d.book` and value the diagonal of `d.op`, read on the
  cells of the booking only (so `reads` holds by construction, for every atom of every state).
* The plus evaluation of PV (`Frame.ev`, `plus : σ`) puts the whole configuration `X.plus` on a
  cell, of which `dec` reads the cell's own sites: the plus label of a cell is the restriction of
  `X.plus`, as spec 2.1.8 asks. Padding does not change the plus evaluation.

Why this option (work order, D1): every PV theorem (`full_eq_conn`, `*_local`, `shells_good`,
`comm_local`, `*_eq_zero`) applies verbatim to `lift W` with the atoms `atomOf`; what has to be
proved is only the dictionary below (`pull` is linear, `pull ∘ lift = id`, `lift` maps
`SupportedOn (phys K)` to `PV.Local K`, `pull` maps `PV.Local K` back to `SupportedOn (phys K)`,
`PV.Frame.E (enc u) = Re D u u`, commutation of a diagonal atom transfers). A dependent label type
would need a new `PV.Frame` and a re-proof of all of `PVTelescope` and `PVShell`; restating PV in
`Op L` would re-prove the same 1100 lines. -/

noncomputable section
open scoped Classical

namespace PX

open MBL ImbrieModel

namespace Transfer
variable {L : ℕ} (P : Partition L)

/-- Cell configurations: each cell carries a whole configuration (padding). -/
abbrev Cfg := PV.Cfg P.n (Config L)
abbrev Mat := PV.Mat P.n (Config L)

/-- Read each site from its own cell. -/
def dec (c : Cfg P) : Config L := fun i => c (P.cellOf i) i

/-- Put `u` on every cell, padded by `0`. -/
def enc (u : Config L) : Cfg P := fun j i => if i ∈ P.cell j then u i else 0

/-- Same padding. -/
def Pad (c c' : Cfg P) : Prop := ∀ j i, i ∉ P.cell j → c j i = c' j i

/-- `W ⊗ 1_padding`. -/
def lift (W : Op L) : Mat P := fun c c' => if Pad P c c' then W (dec P c) (dec P c') else 0

/-- Restriction to padded-by-zero configurations. -/
def pull (X : Mat P) : Op L := fun u v => X (enc P u) (enc P v)

/-- A PV atom from an atom of the state: support its booking, value the real part of its
diagonal, read with every cell off the booking replaced by `0`. -/
def atomOf (d : Atom L P.n) : PV.Atom P.n (Config L) where
  sup := d.book
  val := fun c => (d.op (dec P (PV.splice d.book c fun _ => 0)) (dec P (PV.splice d.book c fun _ => 0))).re
  reads := fun u u' h => by
    have : PV.splice d.book u (fun _ => 0) = PV.splice d.book u' (fun _ => 0) := by
      funext j
      by_cases hj : j ∈ d.book <;> simp [PV.splice, hj, h j]
    simp only [this]

/-! ### The dictionary (statements; proofs: work order items X1–X9) -/

theorem dec_enc (u : Config L) : dec P (enc P u) = u := by
  funext i
  simp [dec, enc, P.mem_cellOf i]

theorem dec_splice (K : Finset (Fin P.n)) (c w : Cfg P) :
    dec P (PV.splice K c w) = MBL.splice (P.phys K) (dec P c) (dec P w) := by
  funext i
  by_cases hk : P.cellOf i ∈ K <;> simp [dec, PV.splice, MBL.splice, P.mem_phys, hk]

theorem enc_splice (K : Finset (Fin P.n)) (u w : Config L) :
    enc P (MBL.splice (P.phys K) u w) = PV.splice K (enc P u) (enc P w) := by
  funext j i
  by_cases hi : i ∈ P.cell j
  · have := P.cellOf_eq hi
    by_cases hj : j ∈ K
    · simp [enc, PV.splice, MBL.splice, hi, hj, P.mem_phys, this]
    · simp [enc, PV.splice, MBL.splice, hi, hj, P.mem_phys, this]
  · by_cases hj : j ∈ K <;> simp [enc, PV.splice, hi, hj]

theorem agreeOff_enc {K : Finset (Fin P.n)} {u v : Config L} (h : ∀ i ∉ P.phys K, u i = v i) :
    PV.AgreeOff K (enc P u) (enc P v) := by
  intro j hj
  funext i
  by_cases hi : i ∈ P.cell j
  · have : i ∉ P.phys K := by rw [P.mem_phys, P.cellOf_eq hi]; exact hj
    simp [enc, hi, h i this]
  · simp [enc, hi]

theorem pad_enc (u v : Config L) : Pad P (enc P u) (enc P v) := by
  intro j i hi
  simp [enc, hi]

theorem pull_lift (W : Op L) : pull P (lift P W) = W := by
  ext u v
  simp [pull, lift, pad_enc, dec_enc]

theorem pull_add (X Y : Mat P) : pull P (X + Y) = pull P X + pull P Y := rfl
theorem pull_sum {ι : Type*} (s : Finset ι) (X : ι → Mat P) :
    pull P (∑ i ∈ s, X i) = ∑ i ∈ s, pull P (X i) := by
  ext u v
  simp [pull, Matrix.sum_apply]

/-- `lift` sends an operator supported on `I(K)` to a PV-local matrix on `K`. -/
theorem lift_local {K : Finset (Fin P.n)} {W : Op L} (h : MFI.SupportedOn (P.phys K) W) :
    PV.Local K (lift P W) := by
  have hE := ImbrieModel.CrowdedRun.entries_of_support h
  constructor
  · intro c c' hn
    unfold lift
    split_ifs with hp
    · apply hE.zero
      intro hag
      apply hn
      intro j hj
      funext i
      by_cases hi : i ∈ P.cell j
      · have hc := P.cellOf_eq hi
        have := hag i (by rw [P.mem_phys, hc]; exact hj)
        simpa [dec, hc] using this
      · exact hp j i hi
    · rfl
  · intro c c' hag w
    have hiff : Pad P (PV.splice K c w) (PV.splice K c' w) ↔ Pad P c c' := by
      constructor
      · intro hp j i hi
        by_cases hj : j ∈ K
        · simpa [PV.splice, hj] using hp j i hi
        · rw [hag j hj]
      · intro hp j i hi
        by_cases hj : j ∈ K
        · simpa [PV.splice, hj] using hp j i hi
        · simp [PV.splice, hj]
    by_cases hp : Pad P c c'
    · simp only [lift, hiff.2 hp, hp, ↓reduceIte, dec_splice]
      apply hE.splice
      intro i hi
      have hj : P.cellOf i ∉ K := by rwa [P.mem_phys] at hi
      simp [dec, hag _ hj]
    · have hq : ¬ Pad P (PV.splice K c w) (PV.splice K c' w) := fun h => hp (hiff.1 h)
      simp only [lift, hp, hq, ↓reduceIte]

/-- `pull` sends a PV-local matrix on `K` to an operator supported on `I(K)`. -/
theorem pull_supported {K : Finset (Fin P.n)} {X : Mat P} (h : PV.Local K X) :
    MFI.SupportedOn (P.phys K) (pull P X) := by
  apply ImbrieModel.CrowdedRun.Entries.support
  constructor
  · intro u v hn
    apply h.zero
    intro hag
    apply hn
    intro i hi
    have := hag (P.cellOf i) (by rwa [P.mem_phys] at hi)
    have := congrFun this i
    simpa [enc, P.mem_cellOf i] using this
  · intro u v hn w
    have hag := agreeOff_enc P hn
    simp only [pull, enc_splice]
    exact h.splice _ _ hag _

/-- On an atom supported on its booking, `atomOf` reads the diagonal at `dec`. -/
theorem atomOf_val {d : Atom L P.n} (h : MFI.SupportedOn (P.phys d.book) d.op) (c : Cfg P) :
    (atomOf P d).val c = (d.op (dec P c) (dec P c)).re := by
  show (d.op (dec P (PV.splice d.book c fun _ => 0)) (dec P (PV.splice d.book c fun _ => 0))).re = _
  congr 1
  apply ImbrieModel.CrowdedRun.diagonal_reads h
  intro i hi
  have : P.cellOf i ∈ d.book := by rwa [P.mem_phys] at hi
  simp [dec, PV.splice, this]

/-- Commutation with a diagonal atom transfers to PV's entrywise commutation. -/
theorem commutes_lift {d : Atom L P.n} (hd : d.op.IsDiag)
    (hs : MFI.SupportedOn (P.phys d.book) d.op) {W : Op L} (h : Commute d.op W) :
    PV.Commutes (atomOf P d) (lift P W) := by
  intro c c' hne
  have hW : W (dec P c) (dec P c') ≠ 0 := by
    intro h0
    apply hne
    simp [lift, h0]
  have hd : d.op = Matrix.diagonal d.op.diag := (Matrix.IsDiag.diagonal_diag hd).symm
  have e := congrFun (congrFun h.eq (dec P c)) (dec P c')
  rw [hd, Matrix.diagonal_mul, Matrix.mul_diagonal] at e
  have : d.op (dec P c) (dec P c) = d.op (dec P c') (dec P c') := by
    have e2 : W (dec P c) (dec P c') * d.op (dec P c) (dec P c) =
        W (dec P c) (dec P c') * d.op (dec P c') (dec P c') := by
      simp only [Matrix.diag_apply] at e
      linear_combination e
    exact mul_left_cancel₀ hW e2
  rw [atomOf_val P hs, atomOf_val P hs, this]

/-- `pull` of an entrywise scalar multiple of `lift W`. -/
theorem pull_ofScalar_lift (s : Cfg P → Cfg P → ℝ) (W : Op L) (u v : Config L) :
    pull P (PV.ofScalar s (lift P W)) u v = (s (enc P u) (enc P v) : ℂ) * W u v := by
  simp [PV.ofScalar, pull, lift, pad_enc, dec_enc]

end Transfer

/-! ## The PV frame of a principal -/

/-- Lowest / highest cell index of a booking (`0` if empty). -/
def lo {n : ℕ} (B : Finset (Fin n)) : ℕ := if h : B.Nonempty then (B.min' h).val else 0
def hi {n : ℕ} (B : Finset (Fin n)) : ℕ := if h : B.Nonempty then (B.max' h).val else 0

namespace State
variable {L : ℕ} (X : State L)

/-- The PV frame of a principal with booking `B`: plus label `X.plus`, principal `[lo B, hi B]`,
the atoms of `X` through `atomOf`. -/
def pvFrame (B : Finset (Fin X.part.n)) : PV.Frame X.part.n (Config L) X.aIdx where
  plus := X.plus
  p := lo B
  q := hi B
  atom := fun j => Transfer.atomOf X.part (X.atom j)

/-- The positive class of PV (`pos`): the positive atoms. -/
def posSet : Set X.aIdx := {j | (X.atom j).IsPos}

/-- `E (enc u) = Re D u u` when every atom is supported on its booking. -/
theorem pvFrame_E {B : Finset (Fin X.part.n)}
    (h : ∀ j, MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op) (u : Config L) :
    (X.pvFrame B).E (Transfer.enc X.part u) = (X.D u u).re := by
  have hv : ∀ j, ((X.pvFrame B).atom j).val (Transfer.enc X.part u) = ((X.atom j).op u u).re := by
    intro j
    show (Transfer.atomOf X.part (X.atom j)).val _ = _
    rw [Transfer.atomOf_val _ (h j), Transfer.dec_enc]
  simp only [PV.Frame.E, hv, State.D, Matrix.sum_apply, Complex.re_sum]

/-- The principal of the frame is the booking itself, for a consecutive booking. -/
theorem pvFrame_P {B : Finset (Fin X.part.n)} (h : X.part.IsBooking B) : (X.pvFrame B).P = B := by
  obtain ⟨hne, hiv⟩ := h
  ext i
  rw [PV.Frame.mem_P]
  simp only [pvFrame, lo, hi, hne, ↓reduceDIte]
  constructor
  · rintro ⟨h1, h2⟩
    exact hiv _ _ i (B.min'_mem hne) (B.max'_mem hne) h1 h2
  · intro hi'
    exact ⟨B.min'_le _ hi', B.le_max' _ hi'⟩

end State

end PX
