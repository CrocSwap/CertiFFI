/- SPDX-License-Identifier: Apache-2.0 -/
module

/-! Concrete secp256k1 16-entry generator table (`CT_G_TABLE[0..15]` from `ct_ec_table.h`)
with kernel-verified canonicality, curve membership (`y² ≡ x³ + 7 (mod p)`), and
chord/tangent recurrence (`T[i+1] = T[i] + G` for all `i < 15`). Zero external imports. -/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table

set_option autoImplicit false

def secpP : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
def secpGx : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
def secpGy : Nat := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8

structure FeLimbs where
  d0 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  deriving DecidableEq

def FeLimbs.toNat (a : FeLimbs) : Nat :=
  a.d0 + a.d1 * 2 ^ 64 + a.d2 * 2 ^ 128 + a.d3 * 2 ^ 192

structure GeRow where
  x : FeLimbs
  y : FeLimbs
  inf : Bool
  deriving DecidableEq

def ctGTable : Fin 16 → GeRow
  | ⟨0, _⟩ => ⟨⟨0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000⟩, ⟨0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000⟩, true⟩
  | ⟨1, _⟩ => ⟨⟨0x59f2815b16f81798, 0x029bfcdb2dce28d9, 0x55a06295ce870b07, 0x79be667ef9dcbbac⟩, ⟨0x9c47d08ffb10d4b8, 0xfd17b448a6855419, 0x5da4fbfc0e1108a8, 0x483ada7726a3c465⟩, false⟩
  | ⟨2, _⟩ => ⟨⟨0xabac09b95c709ee5, 0x5c778e4b8cef3ca7, 0x3045406e95c07cd8, 0xc6047f9441ed7d6d⟩, ⟨0x236431a950cfe52a, 0xf7f632653266d0e1, 0xa3c58419466ceaee, 0x1ae168fea63dc339⟩, false⟩
  | ⟨3, _⟩ => ⟨⟨0x8601f113bce036f9, 0xb531c845836f99b0, 0x49344f85f89d5229, 0xf9308a019258c310⟩, ⟨0x6cb9fd7584b8e672, 0x6500a99934c2231b, 0x0fe337e62a37f356, 0x388f7b0f632de814⟩, false⟩
  | ⟨4, _⟩ => ⟨⟨0x74fa94abe8c4cd13, 0xcc6c13900ee07584, 0x581e4904930b1404, 0xe493dbf1c10d80f3⟩, ⟨0xcfe97bdc47739922, 0xd967ae33bfbdfe40, 0x5642e2098ea51448, 0x51ed993ea0d455b7⟩, false⟩
  | ⟨5, _⟩ => ⟨⟨0xcba8d569b240efe4, 0xe88b84bddc619ab7, 0x55b4a7250a5c5128, 0x2f8bde4d1a072093⟩, ⟨0xdca87d3aa6ac62d6, 0xf788271bab0d6840, 0xd4dba9dda6c9c426, 0xd8ac222636e5e3d6⟩, false⟩
  | ⟨6, _⟩ => ⟨⟨0x2f057a1460297556, 0x82f6472f8568a18b, 0x20453a14355235d3, 0xfff97bd5755eeea4⟩, ⟨0x3c870c36b075f297, 0xde80f0f6518fe4a0, 0xf3be96017f45c560, 0xae12777aacfbb620⟩, false⟩
  | ⟨7, _⟩ => ⟨⟨0xe92bddedcac4f9bc, 0x3d419b7e0330e39c, 0xa398f365f2ea7a0e, 0x5cbdf0646e5db4ea⟩, ⟨0xa5082628087264da, 0xa813d0b813fde7b5, 0xa3178d6d861a54db, 0x6aebca40ba255960⟩, false⟩
  | ⟨8, _⟩ => ⟨⟨0x67784ef3e10a2a01, 0x0a1bdd05e5af888a, 0xaff3843fb70f3c2f, 0x2f01e5e15cca351d⟩, ⟨0xb5da2cb76cbde904, 0xc2e213d6ba5b7617, 0x293d082a132d13b4, 0x5c4da8a741539949⟩, false⟩
  | ⟨9, _⟩ => ⟨⟨0xc35f110dfc27ccbe, 0xe09796974c57e714, 0x09ad178a9f559abd, 0xacd484e2f0c7f653⟩, ⟨0x05cc262ac64f9c37, 0xadd888a4375f8e0f, 0x64380971763b61e9, 0xcc338921b0a7d9fd⟩, false⟩
  | ⟨10, _⟩ => ⟨⟨0x52a68e2a47e247c7, 0x3442d49b1943c2b7, 0x35477c7b1ae6ae5d, 0xa0434d9e47f3c862⟩, ⟨0x3cbee53b037368d7, 0x6f794c2ed877a159, 0xa3b6c7e693a24c69, 0x893aba425419bc27⟩, false⟩
  | ⟨11, _⟩ => ⟨⟨0xbbec17895da008cb, 0x5649980be5c17891, 0x5ef4246b70c65aac, 0x774ae7f858a9411e⟩, ⟨0x301d74c9c953c61b, 0x372db1e2dff9d6a8, 0x0243dd56d7b7b365, 0xd984a032eb6b5e19⟩, false⟩
  | ⟨12, _⟩ => ⟨⟨0xc5b0f47070afe85a, 0x687cf4419620095b, 0x15c38f004d734633, 0xd01115d548e7561b⟩, ⟨0x6b051b13f4062327, 0x79238c5dd9a86d52, 0xa8b64537e17bd815, 0xa9f34ffdc815e0d7⟩, false⟩
  | ⟨13, _⟩ => ⟨⟨0xdeeddf8f19405aa8, 0xb075fbc6610e58cd, 0xc7d1d205c3748651, 0xf28773c2d975288b⟩, ⟨0x29b5cb52db03ed81, 0x3a1a06da521fa91f, 0x758212eb65cdaf47, 0x0ab0902e8d880a89⟩, false⟩
  | ⟨14, _⟩ => ⟨⟨0xe49b241a60e823e4, 0x26aa7b63678949e6, 0xfd64e67f07d38e32, 0x499fdf9e895e719c⟩, ⟨0xc65f40d403a13f5b, 0x464279c27a3f95bc, 0x90f044e4a7b3d464, 0xcac2f6c4b54e8551⟩, false⟩
  | ⟨15, _⟩ => ⟨⟨0x44adbcf8e27e080e, 0x31e5946f3c85f79e, 0x5a465ae3095ff411, 0xd7924d4f7d43ea96⟩, ⟨0xc504dc9ff6a26b58, 0xea40af2bd896d3a5, 0x83842ec228cc6def, 0x581e2872a86c72a6⟩, false⟩
  | ⟨n + 16, h⟩ => absurd h (by omega)

def onCurve (r : GeRow) : Bool :=
  if r.inf then r.x.toNat == 0 && r.y.toNat == 0
  else
    let x := r.x.toNat
    let y := r.y.toNat
    x < secpP && y < secpP && (y * y) % secpP == (x * x * x + 7) % secpP

theorem ctGTable_onCurve (i : Fin 16) : onCurve (ctGTable i) = true := by
  revert i; decide

/-- Explicit slope witness `λ_i` for `T[i] + G = T[i+1]` (`i = 1..14`). -/
def stepSlope : Nat → Nat
  | 1 => 0xcb35b28428101a303eb9d1235992ac63f58857c2f631ee6936d3aebbeddcd1b1
  | 2 => 0x342119815c0f816f31f431a9fe98a6c76d11425ecaeaecf2d0ef6def197c56b0
  | 3 => 0x01e76498623c9bf4359a24f6aa81177b87cc933e25f168b1a5e88351136f7a36
  | 4 => 0x82b5a391701db61f5678809054594a583cc8b36b2a608ad9d28e6dc6eb6b1b61
  | 5 => 0x2155db9cc88162f8dc8a479b4272b820464c20983f4318141ad1f165260d7144
  | 6 => 0xad2b3931a9891201744bcc89bbb32e3afd8deed03753e4e36ff188142c1ae831
  | 7 => 0x469a7a7db759d8e67ac326fa187092ddcc00ca7aef15f15a46bc7767ae250a2e
  | 8 => 0x507c91e1644f2fa97a18a2d25744361310455a8629b1d15c1a03c1dcd202f6b7
  | 9 => 0x9e6388d8990a1405388f26a6c8c1e959be7276638179b762caa76256d450d3a4
  | 10 => 0x80ccf598e70f59f4d79dd8250a2e60bfe47af2e2743c902a2b3b2654c8935a95
  | 11 => 0xa0a0fac7dc0d4d5749f7d064b92ff27e4b76390afad2faa565039f17ec60aac2
  | 12 => 0x843a0d0fe6a4b537f70d8aa6538c54c1e7dbf41c5538b8bae8e1fce0fa921a9c
  | 13 => 0xdce567ee86b02a0cc8ceee0a1ae8b81c50d8444eb98fcd9d40e74f69d7d28494
  | 14 => 0x25c5c9307759a75241f547426a6095a0bb85d8b106acfcd2732e68d811be1c9e
  | _ => 0

def checkAddStep (i : Nat) (hi : i < 15) : Bool :=
  let cur := ctGTable ⟨i, by omega⟩
  let nxt := ctGTable ⟨i + 1, by omega⟩
  if i == 0 then
    !nxt.inf && nxt.x.toNat == secpGx && nxt.y.toNat == secpGy
  else
    let xi := cur.x.toNat
    let yi := cur.y.toNat
    let xn := nxt.x.toNat
    let yn := nxt.y.toNat
    let lam := stepSlope i
    let slopeOk :=
      if i == 1 then (2 * yi * lam) % secpP == (3 * xi * xi) % secpP
      else (xi != secpGx) && (((xi + secpP - secpGx) * lam) % secpP == (yi + secpP - secpGy) % secpP)
    let xOk := (xn + xi + secpGx) % secpP == (lam * lam) % secpP
    let yOk := (yn + yi) % secpP == (lam * (xi + secpP - xn)) % secpP
    !cur.inf && !nxt.inf && lam < secpP && slopeOk && xOk && yOk

theorem ctGTable_addSteps (i : Fin 15) : checkAddStep i.val i.isLt = true := by
  revert i; decide

end CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table
end
