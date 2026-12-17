import MetaSeqFormal.Basic

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

/-!
Auto-generated exact Q(sqrt(D)) multi-block JSR polytope certificates for ALL 8
Suite 3 benchmark instances of Paper D (Table 4) plus Paper C Theorem 3 (rho_ab(a_2 mod 2)).
Zero floating-point numbers: ready for pure Lean 4 kernel `decide` certification.
-/

namespace MetaSeqFormal.PolytopeCertsCD

open MetaSeqFormal

structure BlockPolytopeData (D : Int) where
  offset : Nat
  dim : Nat
  K : Nat
  B0 : List (List QRat)
  B1 : List (List QRat)
  verts : List (List (QSqrt D))
  pivIndices : List Nat
  vSubInv : List (List (QSqrt D))
  witnesses : List (List (List (QSqrt D)))
  deriving Repr

structure MultiBlockJSRData (D : Int) where
  dimFull : Nat
  L : Nat
  lam : QSqrt D
  M0 : List (List QRat)
  M1 : List (List QRat)
  P : List (List QRat)
  PInv : List (List QRat)
  words : List (List (Fin 2))
  blocks : List (BlockPolytopeData D)
  deriving Repr

private def a2ProtoFullCert_blk0 : BlockPolytopeData 1 where
  offset := 0
  dim := 1
  K := 1
  B0 := [
    [{ num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 1, den := 2 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def a2ProtoFullCert_blk1 : BlockPolytopeData 1 where
  offset := 1
  dim := 4
  K := 6
  B0 := [
    [{ num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 5, den := 1 }, { num := -2, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 2, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -2, den := 1 }, { num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 2, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 5, den := 2 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 1, den := 2 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := 0, den := 1 }⟩],
    [⟨{ num := -1, den := 2 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 4 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 2 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0, 1, 2, 3]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 2, den := 5 }, { num := 0, den := 1 }⟩, ⟨{ num := 2, den := 5 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := -1, den := 2 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 20 }, { num := 0, den := 1 }⟩, ⟨{ num := 4, den := 5 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 20 }, { num := 0, den := 1 }⟩, ⟨{ num := 9, den := 20 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 5 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 5 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 4, den := 5 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 5 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 9, den := 20 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 5 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def a2ProtoFullCert_blk2 : BlockPolytopeData 1 where
  offset := 5
  dim := 1
  K := 1
  B0 := [
    [{ num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 2, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 1, den := 2 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

def a2ProtoFullCert : MultiBlockJSRData 1 where
  dimFull := 6
  L := 1
  lam := ⟨{ num := 2, den := 1 }, { num := 0, den := 1 }⟩
  M0 := [
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -2, den := 1 }, { num := 2, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 3, den := 1 }, { num := -1, den := 1 }, { num := 10, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 2, den := 1 }, { num := 1, den := 1 }, { num := 4, den := 1 }, { num := -1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := -2, den := 1 }, { num := -4, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }]
  ]
  M1 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -2, den := 1 }, { num := 2, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 5, den := 1 }, { num := -5, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := -1, den := 1 }, { num := 4, den := 1 }]
  ]
  P := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := -5, den := 2 }, { num := 0, den := 1 }, { num := 2, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 2 }, { num := 0, den := 1 }, { num := -3, den := 2 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 6, den := 1 }, { num := 1, den := 1 }, { num := -5, den := 2 }, { num := -5, den := 2 }, { num := -5, den := 2 }, { num := 0, den := 1 }],
    [{ num := -2, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 2 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := -2, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 2 }, { num := 1, den := 1 }, { num := 0, den := 1 }]
  ]
  PInv := [
    [{ num := 0, den := 1 }, { num := 7, den := 2 }, { num := 3, den := 2 }, { num := 8, den := 1 }, { num := 7, den := 1 }, { num := 33, den := 2 }],
    [{ num := 0, den := 1 }, { num := -6, den := 1 }, { num := -4, den := 1 }, { num := -12, den := 1 }, { num := -12, den := 1 }, { num := -24, den := 1 }],
    [{ num := 0, den := 1 }, { num := 18, den := 1 }, { num := 10, den := 1 }, { num := 40, den := 1 }, { num := 38, den := 1 }, { num := 82, den := 1 }],
    [{ num := 0, den := 1 }, { num := -2, den := 1 }, { num := -2, den := 1 }, { num := -4, den := 1 }, { num := -4, den := 1 }, { num := -8, den := 1 }],
    [{ num := 0, den := 1 }, { num := -10, den := 1 }, { num := -6, den := 1 }, { num := -22, den := 1 }, { num := -22, den := 1 }, { num := -44, den := 1 }],
    [{ num := 1, den := 1 }, { num := 2, den := 1 }, { num := 2, den := 1 }, { num := 4, den := 1 }, { num := 4, den := 1 }, { num := 8, den := 1 }]
  ]
  words := [[0], [1]]
  blocks := [a2ProtoFullCert_blk0, a2ProtoFullCert_blk1, a2ProtoFullCert_blk2]

private def w03m2FullCert_blk0 : BlockPolytopeData 1 where
  offset := 0
  dim := 1
  K := 1
  B0 := [
    [{ num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def w03m2FullCert_blk1 : BlockPolytopeData 1 where
  offset := 1
  dim := 2
  K := 2
  B0 := [
    [{ num := 0, den := 1 }, { num := 5, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }]
  ]
  B1 := [
    [{ num := 1, den := 1 }, { num := 2, den := 1 }],
    [{ num := 1, den := 1 }, { num := 2, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 5, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0, 1]
  vSubInv := [
    [⟨{ num := -1, den := 4 }, { num := 0, den := 1 }⟩, ⟨{ num := 3, den := 4 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 5, den := 4 }, { num := 0, den := 1 }⟩, ⟨{ num := -3, den := 4 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 5, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 7, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

def w03m2FullCert : MultiBlockJSRData 1 where
  dimFull := 3
  L := 1
  lam := ⟨{ num := 3, den := 1 }, { num := 0, den := 1 }⟩
  M0 := [
    [{ num := 0, den := 1 }, { num := 5, den := 1 }, { num := 4, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }]
  ]
  M1 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 2, den := 1 }, { num := 3, den := 1 }]
  ]
  P := [
    [{ num := -1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }],
    [{ num := -1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }]
  ]
  PInv := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  words := [[0], [1]]
  blocks := [w03m2FullCert_blk0, w03m2FullCert_blk1]

private def b2FullCert_blk0 : BlockPolytopeData 17 where
  offset := 0
  dim := 4
  K := 7
  B0 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 3 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 11, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -6, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 4, den := 3 }, { num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -7, den := 16 }, { num := 1, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := -203, den := 2304 }, { num := 29, den := 2304 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 145, den := 576 }, { num := 29, den := 576 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 71, den := 44 }, { num := 15, den := 44 }⟩, ⟨{ num := -10, den := 11 }, { num := -2, den := 11 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := -1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 11, den := 48 }, { num := 1, den := 16 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 203, den := 768 }, { num := -29, den := 768 }⟩, ⟨{ num := 29, den := 384 }, { num := 29, den := 384 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1015, den := 768 }, { num := 319, den := 768 }⟩, ⟨{ num := -319, den := 384 }, { num := -29, den := 128 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0, 1, 2, 3]
  vSubInv := [
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 49, den := 8 }, { num := -9, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1507, den := 64 }, { num := 363, den := 64 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 67, den := 8 }, { num := -11, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -2189, den := 64 }, { num := 517, den := 64 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 360, den := 29 }, { num := -72, den := 29 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 13, den := 8 }, { num := -3, den := 8 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -54, den := 29 }, { num := 18, den := 29 }⟩, ⟨{ num := -78, den := 29 }, { num := 18, den := 29 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 12, den := 29 }, { num := 36, den := 319 }⟩, ⟨{ num := -84, den := 319 }, { num := 12, den := 319 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -37, den := 16 }, { num := 11, den := 16 }⟩, ⟨{ num := -39, den := 16 }, { num := 9, den := 16 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 99, den := 16 }, { num := -21, den := 16 }⟩, ⟨{ num := 77, den := 16 }, { num := -19, den := 16 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -450, den := 29 }, { num := 114, den := 29 }⟩, ⟨{ num := -411, den := 29 }, { num := 99, den := 29 }⟩],
      [⟨{ num := 21, den := 4 }, { num := -5, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -324, den := 29 }, { num := 84, den := 29 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -8, den := 11 }, { num := 4, den := 11 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 21, den := 4 }, { num := -5, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -203, den := 192 }, { num := 29, den := 64 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 21, den := 4 }, { num := -5, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -2639, den := 192 }, { num := 667, den := 192 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 30305, den := 512 }, { num := -7337, den := 512 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 216, den := 29 }, { num := -48, den := 29 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 33, den := 32 }, { num := -7, den := 32 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 360, den := 319 }, { num := -24, den := 319 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 23, den := 176 }, { num := -1, den := 176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 49, den := 8 }, { num := -11, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 957, den := 1024 }, { num := -203, den := 1024 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -89, den := 8 }, { num := 23, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -5365, den := 3072 }, { num := 1363, den := 3072 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1008, den := 29 }, { num := -240, den := 29 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 21, den := 4 }, { num := -5, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -324, den := 29 }, { num := 84, den := 29 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 21, den := 4 }, { num := -5, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 21, den := 4 }, { num := -5, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -473, den := 32 }, { num := 121, den := 32 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 203, den := 32 }, { num := -145, den := 96 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -319, den := 16 }, { num := 319, den := 64 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -2871, den := 256 }, { num := 2233, den := 768 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 21, den := 4 }, { num := -5, den := 4 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 19, den := 22 }, { num := -5, den := 22 }⟩, ⟨{ num := 34, den := 11 }, { num := -6, den := 11 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 623, den := 16 }, { num := -151, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -16181, den := 128 }, { num := 3949, den := 128 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -12, den := 1 }, { num := 84, den := 29 }⟩, ⟨{ num := 24, den := 29 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 21, den := 4 }, { num := -5, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -203, den := 192 }, { num := 29, den := 64 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1305, den := 128 }, { num := -319, den := 128 }⟩, ⟨{ num := 2813, den := 96 }, { num := -667, den := 96 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def b2FullCert_blk1 : BlockPolytopeData 17 where
  offset := 4
  dim := 2
  K := 6
  B0 := [
    [{ num := 1, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }, { num := -1, den := 1 }],
    [{ num := 1, den := 1 }, { num := 2, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 15, den := 4 }, { num := -3, den := 4 }⟩, ⟨{ num := 5, den := 2 }, { num := -1, den := 2 }⟩],
    [⟨{ num := 5, den := 2 }, { num := -1, den := 2 }⟩, ⟨{ num := 15, den := 4 }, { num := -3, den := 4 }⟩],
    [⟨{ num := -5, den := 2 }, { num := 1, den := 2 }⟩, ⟨{ num := 25, den := 4 }, { num := -5, den := 4 }⟩],
    [⟨{ num := -15, den := 4 }, { num := 3, den := 4 }⟩, ⟨{ num := 25, den := 4 }, { num := -5, den := 4 }⟩]
  ]
  pivIndices := [0, 1]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 5, den := 4 }, { num := -1, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 15, den := 8 }, { num := -3, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 63, den := 4 }, { num := -15, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 5, den := 4 }, { num := -1, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 273, den := 16 }, { num := -65, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 15, den := 8 }, { num := -3, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 231, den := 16 }, { num := -55, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 25, den := 8 }, { num := -5, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 189, den := 16 }, { num := -45, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 25, den := 8 }, { num := -5, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 5, den := 8 }, { num := -1, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 63, den := 16 }, { num := -15, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 35, den := 8 }, { num := -7, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 21, den := 8 }, { num := -5, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 5, den := 1 }, { num := -1, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 17, den := 4 }, { num := -17, den := 20 }⟩, ⟨{ num := 1, den := 2 }, { num := -1, den := 10 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 13, den := 4 }, { num := -13, den := 20 }⟩, ⟨{ num := 3, den := 4 }, { num := -3, den := 20 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 5 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 5 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3, den := 4 }, { num := -3, den := 20 }⟩, ⟨{ num := 13, den := 4 }, { num := -13, den := 20 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := -1, den := 10 }⟩, ⟨{ num := 17, den := 4 }, { num := -17, den := 20 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 21, den := 8 }, { num := -5, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 5, den := 1 }, { num := -1, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 63, den := 16 }, { num := -15, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 35, den := 8 }, { num := -7, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 5, den := 8 }, { num := -1, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 15, den := 8 }, { num := -3, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 189, den := 16 }, { num := -45, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 25, den := 8 }, { num := -5, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 231, den := 16 }, { num := -55, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 25, den := 8 }, { num := -5, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 273, den := 16 }, { num := -65, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 15, den := 8 }, { num := -3, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 63, den := 4 }, { num := -15, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 5, den := 4 }, { num := -1, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 5, den := 4 }, { num := -1, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 15, den := 8 }, { num := -3, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 63, den := 4 }, { num := -15, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 5, den := 4 }, { num := -1, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 273, den := 16 }, { num := -65, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 15, den := 8 }, { num := -3, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 231, den := 16 }, { num := -55, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 25, den := 8 }, { num := -5, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 189, den := 16 }, { num := -45, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 25, den := 8 }, { num := -5, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 5, den := 8 }, { num := -1, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 63, den := 16 }, { num := -15, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 35, den := 8 }, { num := -7, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 21, den := 8 }, { num := -5, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 5, den := 1 }, { num := -1, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 17, den := 4 }, { num := -17, den := 20 }⟩, ⟨{ num := 1, den := 2 }, { num := -1, den := 10 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 13, den := 4 }, { num := -13, den := 20 }⟩, ⟨{ num := 3, den := 4 }, { num := -3, den := 20 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 5 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 5 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3, den := 4 }, { num := -3, den := 20 }⟩, ⟨{ num := 13, den := 4 }, { num := -13, den := 20 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := -1, den := 10 }⟩, ⟨{ num := 17, den := 4 }, { num := -17, den := 20 }⟩],
      [⟨{ num := -21, den := 20 }, { num := 1, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 21, den := 4 }, { num := -21, den := 20 }⟩],
      [⟨{ num := -63, den := 40 }, { num := 3, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 19, den := 4 }, { num := -19, den := 20 }⟩]
    ],
    [
      [⟨{ num := -1, den := 4 }, { num := 1, den := 20 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3, den := 5 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -3, den := 4 }, { num := 3, den := 20 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 4, den := 5 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -189, den := 40 }, { num := 9, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 17, den := 4 }, { num := -17, den := 20 }⟩],
      [⟨{ num := -231, den := 40 }, { num := 11, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 9, den := 2 }, { num := -9, den := 10 }⟩],
      [⟨{ num := -273, den := 40 }, { num := 13, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 7, den := 2 }, { num := -7, den := 10 }⟩],
      [⟨{ num := -63, den := 10 }, { num := 3, den := 2 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 11, den := 4 }, { num := -11, den := 20 }⟩]
    ]
  ]

private def b2FullCert_blk2 : BlockPolytopeData 17 where
  offset := 6
  dim := 1
  K := 1
  B0 := [
    [{ num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 5, den := 4 }, { num := -1, den := 4 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

def b2FullCert : MultiBlockJSRData 17 where
  dimFull := 7
  L := 3
  lam := ⟨{ num := 5, den := 2 }, { num := 1, den := 2 }⟩
  M0 := [
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -2, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }, { num := 2, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }]
  ]
  M1 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }, { num := 2, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 4, den := 1 }, { num := -1, den := 1 }, { num := 3, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := -2, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 1, den := 1 }, { num := -1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := -1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  P := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 2, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := -2, den := 1 }, { num := -1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }],
    [{ num := -2, den := 1 }, { num := -1, den := 1 }, { num := -2, den := 1 }, { num := -1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := -1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := -5, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := -1, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }, { num := 2, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 3, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }]
  ]
  PInv := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := -5, den := 3 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := -3, den := 1 }, { num := -1, den := 1 }, { num := -1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 2, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 3 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := -1, den := 1 }, { num := -1, den := 1 }, { num := 1, den := 1 }, { num := -2, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 2, den := 1 }, { num := 3, den := 1 }, { num := 2, den := 1 }, { num := 3, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }]
  ]
  words := [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]
  blocks := [b2FullCert_blk0, b2FullCert_blk1, b2FullCert_blk2]

private def v1FullCert_blk0 : BlockPolytopeData 577 where
  offset := 0
  dim := 4
  K := 10
  B0 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 5, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -2, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 3, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 5, den := 4 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 47, den := 5 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -12, den := 5 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 9, den := 4 }, { num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -169, den := 124 }, { num := -5, den := 124 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := -9295, den := 12152 }, { num := -275, den := 12152 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -11275, den := 12152 }, { num := -495, den := 12152 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -131, den := 31 }, { num := -28, den := 155 }⟩, ⟨{ num := 123, den := 124 }, { num := 27, den := 620 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -615, den := 682 }, { num := -27, den := 682 }⟩, ⟨{ num := -25, den := 44 }, { num := -1, den := 44 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := -5, den := 8 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -245, den := 248 }, { num := -5, den := 124 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1859, den := 1519 }, { num := 55, den := 1519 }⟩, ⟨{ num := -4213, den := 3038 }, { num := -165, den := 3038 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := -275, den := 124 }, { num := -275, den := 3038 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -55, den := 124 }, { num := -55, den := 3038 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -13519, den := 3038 }, { num := -517, den := 3038 }⟩, ⟨{ num := 33, den := 31 }, { num := 66, den := 1519 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 383, den := 310 }, { num := 3, den := 62 }⟩, ⟨{ num := -811, den := 620 }, { num := -7, den := 124 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 3075, den := 5456 }, { num := 135, den := 5456 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -4945, den := 5456 }, { num := -205, den := 5456 }⟩]
  ]
  pivIndices := [0, 1, 2, 4]
  vSubInv := [
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -2597, den := 2640 }, { num := -49, den := 2640 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 120 }, { num := 7, den := 120 }⟩],
    [⟨{ num := 127, den := 45 }, { num := -11, den := 90 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -568, den := 27 }, { num := 47, den := 54 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 1043, den := 180 }, { num := -47, den := 180 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -5747, den := 108 }, { num := 239, den := 108 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 23569, den := 2640 }, { num := -931, den := 2640 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -427, den := 120 }, { num := 13, den := 120 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 64631, den := 3894 }, { num := -245, den := 354 }⟩, ⟨{ num := 24705, den := 472 }, { num := -3035, den := 1416 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -71, den := 12 }, { num := 1, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 15190, den := 64251 }, { num := -686, den := 64251 }⟩, ⟨{ num := 8125, den := 5841 }, { num := -10, den := 531 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1225, den := 528 }, { num := -49, den := 528 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 9233, den := 531 }, { num := -385, den := 531 }⟩, ⟨{ num := 5382355, den := 104076 }, { num := -220715, den := 104076 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -9845, den := 168 }, { num := 2915, den := 1176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 64631, den := 3894 }, { num := -245, den := 354 }⟩, ⟨{ num := 68215, den := 1416 }, { num := -933, den := 472 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1421, den := 2904 }, { num := -49, den := 2904 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -3479, den := 264 }, { num := 49, den := 88 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1421, den := 1320 }, { num := -49, den := 1320 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 49, den := 242 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -61397, den := 1056 }, { num := 2597, den := 1056 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -119, den := 6 }, { num := 5, den := 6 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 149, den := 48 }, { num := -5, den := 48 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -2365, den := 336 }, { num := 715, den := 2352 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 893, den := 24 }, { num := -37, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -637, den := 30 }, { num := 49, den := 55 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 75, den := 44 }, { num := -3, den := 44 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -637, den := 176 }, { num := 343, den := 1936 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -5831, den := 132 }, { num := 245, den := 132 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -4147, den := 588 }, { num := 187, den := 588 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 901, den := 48 }, { num := -37, den := 48 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 49, den := 110 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -49, den := 132 }, { num := 49, den := 1452 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 149, den := 48 }, { num := -5, den := 48 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -14749, den := 2112 }, { num := 637, den := 2112 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -143, den := 3 }, { num := 2, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1639, den := 1176 }, { num := -55, den := 1176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -301, den := 96 }, { num := 13, den := 96 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 169, den := 2 }, { num := -7, den := 2 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1519, den := 33 }, { num := 637, den := 330 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 73, den := 88 }, { num := -1, den := 88 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -4949, den := 3872 }, { num := 245, den := 3872 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 29, den := 12 }, { num := -1, den := 12 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -143, den := 40 }, { num := 7, den := 40 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 6611, den := 80 }, { num := -55, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -31, den := 44 }, { num := 3, den := 44 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 43757, den := 528 }, { num := -1813, den := 528 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -2629, den := 294 }, { num := 121, den := 294 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 75, den := 8 }, { num := -3, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -30041, den := 588 }, { num := 1265, den := 588 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3781613, den := 3528 }, { num := -157421, den := 3528 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -247, den := 20 }, { num := 11, den := 20 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 29449, den := 880 }, { num := -245, den := 176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 16121, den := 2904 }, { num := -637, den := 2904 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -637, den := 6 }, { num := 49, den := 11 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 9911, den := 1176 }, { num := -407, den := 1176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1163657, den := 7056 }, { num := 48521, den := 7056 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -49, den := 60 }, { num := 49, den := 660 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -735, den := 484 }, { num := 49, den := 484 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -301, den := 96 }, { num := 13, den := 96 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 36355, den := 576 }, { num := -1507, den := 576 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -310, den := 3 }, { num := 13, den := 3 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -473, den := 336 }, { num := 143, den := 2352 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 399905, den := 14112 }, { num := -16577, den := 14112 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 2149, den := 12 }, { num := -89, den := 12 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -15778, den := 165 }, { num := 441, den := 110 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -101, den := 176 }, { num := 5, den := 176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1201, den := 96 }, { num := -49, den := 96 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 901, den := 48 }, { num := -37, den := 48 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -105787, den := 288 }, { num := 4411, den := 288 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -101, den := 80 }, { num := 1, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 13211, den := 480 }, { num := -539, den := 480 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -1, den := 88 }, { num := 1, den := 88 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 149, den := 48 }, { num := -5, den := 48 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 8281, den := 44 }, { num := -343, den := 44 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 8261, den := 294 }, { num := -341, den := 294 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -972719, den := 1764 }, { num := 40535, den := 1764 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 175, den := 8 }, { num := -7, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -40777, den := 784 }, { num := 1705, den := 784 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 4836007, den := 4704 }, { num := -201223, den := 4704 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 721, den := 24 }, { num := -149, den := 120 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -424787, den := 720 }, { num := 17699, den := 720 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 6223, den := 484 }, { num := -245, den := 484 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -67771, den := 144 }, { num := 2827, den := 144 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -213, den := 4 }, { num := 9, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := -13783, den := 240 }, { num := 583, den := 240 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3675, den := 176 }, { num := -147, den := 176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 6611, den := 196 }, { num := -275, den := 196 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -252527, den := 392 }, { num := 10527, den := 392 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 75, den := 8 }, { num := -3, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 8908625, den := 7056 }, { num := -370865, den := 7056 }⟩, ⟨{ num := -42071095, den := 14112 }, { num := 1751959, den := 14112 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 4207, den := 120 }, { num := -35, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -484297, den := 720 }, { num := 4037, den := 144 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 4263, den := 968 }, { num := -147, den := 968 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1421, den := 264 }, { num := -49, den := 264 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 33055, den := 392 }, { num := -1375, den := 392 }⟩, ⟨{ num := -153549, den := 784 }, { num := 6413, den := 784 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 16121, den := 1320 }, { num := -637, den := 1320 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 2989, den := 726 }, { num := -49, den := 363 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 156265, den := 144 }, { num := -6505, den := 144 }⟩, ⟨{ num := -740465, den := 288 }, { num := 30833, den := 288 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -403, den := 6 }, { num := 17, den := 6 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1603195, den := 14112 }, { num := -66715, den := 14112 }⟩, ⟨{ num := -7600373, den := 28224 }, { num := 317141, den := 28224 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3497, den := 24 }, { num := -145, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -30331, den := 330 }, { num := 637, den := 165 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3005, den := 44 }, { num := -125, den := 44 }⟩, ⟨{ num := -647, den := 4 }, { num := 27, den := 4 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1225, den := 66 }, { num := -49, den := 66 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1372, den := 11 }, { num := 343, den := 66 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -528935, den := 7056 }, { num := 22055, den := 7056 }⟩, ⟨{ num := 2654377, den := 14112 }, { num := -110473, den := 14112 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 49, den := 55 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1127, den := 660 }, { num := 49, den := 660 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 98, den := 121 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1127, den := 484 }, { num := 49, den := 484 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 16525, den := 576 }, { num := -685, den := 576 }⟩, ⟨{ num := -82643, den := 1152 }, { num := 3443, den := 1152 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 50, den := 3 }, { num := -2, den := 3 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -120, den := 1 }, { num := 5, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 181775, den := 14112 }, { num := -7535, den := 14112 }⟩, ⟨{ num := -909073, den := 28224 }, { num := 37873, den := 28224 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -163, den := 6 }, { num := 7, den := 6 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 825, den := 4 }, { num := -103, den := 12 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 490, den := 33 }, { num := -98, den := 165 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -6076, den := 55 }, { num := 1519, den := 330 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 6005, den := 1056 }, { num := -245, den := 1056 }⟩, ⟨{ num := -2705, den := 192 }, { num := 113, den := 192 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -48085, den := 288 }, { num := 2005, den := 288 }⟩, ⟨{ num := 241307, den := 576 }, { num := -10043, den := 576 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1201, den := 96 }, { num := -49, den := 96 }⟩, ⟨{ num := -5951, den := 192 }, { num := 1243, den := 960 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 745, den := 528 }, { num := -25, den := 528 }⟩, ⟨{ num := -301, den := 96 }, { num := 13, den := 96 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -61397, den := 1056 }, { num := 2597, den := 1056 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -442145, den := 1764 }, { num := 18425, den := 1764 }⟩, ⟨{ num := 2218051, den := 3528 }, { num := -13189, den := 504 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -19, den := 6 }, { num := 1, den := 6 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 2198185, den := 4704 }, { num := -91465, den := 4704 }⟩, ⟨{ num := -11017655, den := 9408 }, { num := 458711, den := 9408 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -38617, den := 144 }, { num := 1609, den := 144 }⟩, ⟨{ num := 968539, den := 1440 }, { num := -8063, den := 288 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -637, den := 176 }, { num := 343, den := 1936 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 75, den := 44 }, { num := -3, den := 44 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -40195, den := 72 }, { num := 1675, den := 72 }⟩, ⟨{ num := 201641, den := 144 }, { num := -8393, den := 144 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 901, den := 48 }, { num := -37, den := 48 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -4147, den := 588 }, { num := 187, den := 588 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 149, den := 48 }, { num := -5, den := 48 }⟩, ⟨{ num := -3311, den := 480 }, { num := 143, den := 480 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1885, den := 264 }, { num := 85, den := 264 }⟩, ⟨{ num := 901, den := 48 }, { num := -37, den := 48 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -14749, den := 2112 }, { num := 637, den := 2112 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 149, den := 48 }, { num := -5, den := 48 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -2123935, den := 3528 }, { num := 88495, den := 3528 }⟩, ⟨{ num := 10653929, den := 7056 }, { num := -443465, den := 7056 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -301, den := 96 }, { num := 13, den := 96 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1639, den := 1176 }, { num := -55, den := 1176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 155980, den := 147 }, { num := -6490, den := 147 }⟩, ⟨{ num := -111683, den := 42 }, { num := 32549, den := 294 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -83695, den := 144 }, { num := 3487, den := 144 }⟩, ⟨{ num := 2099053, den := 1440 }, { num := -87373, den := 1440 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -4949, den := 3872 }, { num := 245, den := 3872 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 73, den := 88 }, { num := -1, den := 88 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 66055, den := 2352 }, { num := -55, den := 48 }⟩, ⟨{ num := -327305, den := 4704 }, { num := 13673, den := 4704 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -143, den := 40 }, { num := 7, den := 40 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 6611, den := 80 }, { num := -55, den := 16 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -31, den := 44 }, { num := 3, den := 44 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 199835, den := 192 }, { num := -8315, den := 192 }⟩, ⟨{ num := -1001605, den := 384 }, { num := 41701, den := 384 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -2629, den := 294 }, { num := 121, den := 294 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 181775, den := 1568 }, { num := -7535, den := 1568 }⟩, ⟨{ num := -909073, den := 3136 }, { num := 37873, den := 3136 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -30041, den := 588 }, { num := 1265, den := 588 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3781613, den := 3528 }, { num := -157421, den := 3528 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 29449, den := 880 }, { num := -245, den := 176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -247, den := 20 }, { num := 11, den := 20 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 2185, den := 32 }, { num := -995, den := 352 }⟩, ⟨{ num := -10919, den := 64 }, { num := 455, den := 64 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -10435, den := 16 }, { num := 435, den := 16 }⟩, ⟨{ num := 161975, den := 96 }, { num := -6743, den := 96 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 9911, den := 1176 }, { num := -407, den := 1176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1163657, den := 7056 }, { num := 48521, den := 7056 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1195, den := 132 }, { num := 5, den := 12 }⟩, ⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -301, den := 96 }, { num := 13, den := 96 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 36355, den := 576 }, { num := -1507, den := 576 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -2421485, den := 3528 }, { num := 100925, den := 3528 }⟩, ⟨{ num := 1781725, den := 1008 }, { num := -74173, den := 1008 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -473, den := 336 }, { num := 143, den := 2352 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 399905, den := 14112 }, { num := -16577, den := 14112 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -9845, den := 168 }, { num := 2915, den := 1176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -31505, den := 48 }, { num := 1313, den := 48 }⟩, ⟨{ num := 161975, den := 96 }, { num := -6743, den := 96 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -101, den := 176 }, { num := 5, den := 176 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1201, den := 96 }, { num := -49, den := 96 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 901, den := 48 }, { num := -37, den := 48 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -105787, den := 288 }, { num := 4411, den := 288 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -101, den := 80 }, { num := 1, den := 16 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 13211, den := 480 }, { num := -539, den := 480 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 88 }, { num := 1, den := 88 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 149, den := 48 }, { num := -5, den := 48 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 882245, den := 15576 }, { num := -3283, den := 1416 }⟩, ⟨{ num := 53925, den := 944 }, { num := -2245, den := 944 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 8261, den := 294 }, { num := -341, den := 294 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -972719, den := 1764 }, { num := 40535, den := 1764 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -2365, den := 336 }, { num := 715, den := 2352 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 149, den := 48 }, { num := -5, den := 48 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -40777, den := 784 }, { num := 1705, den := 784 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 4836007, den := 4704 }, { num := -201223, den := 4704 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 721, den := 24 }, { num := -149, den := 120 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -424787, den := 720 }, { num := 17699, den := 720 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 29057, den := 7139 }, { num := -2009, den := 14278 }⟩, ⟨{ num := 19785, den := 5192 }, { num := -75, den := 472 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 601, den := 24 }, { num := -25, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -67771, den := 144 }, { num := 2827, den := 144 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -5195, den := 354 }, { num := 227, den := 354 }⟩, ⟨{ num := -388355, den := 23128 }, { num := 16115, den := 23128 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1176, den := 55 }, { num := -49, den := 55 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1793, den := 60 }, { num := 77, den := 60 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 95207, den := 15576 }, { num := -3479, den := 15576 }⟩, ⟨{ num := 12025, den := 1888 }, { num := -505, den := 1888 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 6611, den := 196 }, { num := -275, den := 196 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -252527, den := 392 }, { num := 10527, den := 392 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1943, den := 708 }, { num := -71, den := 708 }⟩, ⟨{ num := 132275, den := 46256 }, { num := -5555, den := 46256 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 12947, den := 12 }, { num := -539, den := 12 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -2809015, den := 1764 }, { num := 117007, den := 1764 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 4207, den := 120 }, { num := -35, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -484297, den := 720 }, { num := 4037, den := 144 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 42091, den := 28556 }, { num := -931, den := 28556 }⟩, ⟨{ num := 12795, den := 10384 }, { num := -555, den := 10384 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 41993, den := 15576 }, { num := -1225, den := 15576 }⟩, ⟨{ num := 775, den := 708 }, { num := -35, den := 708 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 72, den := 1 }, { num := -3, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -20207, den := 196 }, { num := 121, den := 28 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 25627, den := 7080 }, { num := -2009, den := 15576 }⟩, ⟨{ num := 5197, den := 1416 }, { num := -221, den := 1416 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 122549, den := 85668 }, { num := -2401, den := 85668 }⟩, ⟨{ num := 775, den := 708 }, { num := -35, den := 708 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 61201, den := 66 }, { num := -1274, den := 33 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -198341, den := 144 }, { num := 8261, den := 144 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -6281, den := 354 }, { num := 91, den := 118 }⟩, ⟨{ num := -746845, den := 34692 }, { num := 30965, den := 34692 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 2329, den := 24 }, { num := -97, den := 24 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -63646, den := 441 }, { num := 2662, den := 441 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 56107, den := 1416 }, { num := -769, den := 472 }⟩, ⟨{ num := 797995, den := 17346 }, { num := -33275, den := 17346 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -48265, den := 1947 }, { num := 10339, den := 9735 }⟩, ⟨{ num := -41357, den := 1416 }, { num := 1717, den := 1416 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 7056, den := 121 }, { num := -294, den := 121 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -693, den := 8 }, { num := 29, den := 8 }⟩]
    ]
  ]

private def v1FullCert_blk1 : BlockPolytopeData 577 where
  offset := 4
  dim := 1
  K := 1
  B0 := [
    [{ num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 1, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ],
    [
      [⟨{ num := 25, den := 24 }, { num := -1, den := 24 }⟩]
    ]
  ]

def v1FullCert : MultiBlockJSRData 577 where
  dimFull := 5
  L := 4
  lam := ⟨{ num := 25, den := 2 }, { num := 1, den := 2 }⟩
  M0 := [
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -3, den := 2 }, { num := -3, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -2, den := 1 }, { num := -3, den := 2 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 3, den := 1 }, { num := 9, den := 2 }, { num := 6, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := -4, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 2 }, { num := 2, den := 1 }]
  ]
  M1 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -3, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 3, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }]
  ]
  P := [
    [{ num := -3, den := 1 }, { num := -3, den := 1 }, { num := -3, den := 1 }, { num := 3, den := 1 }, { num := 1, den := 1 }],
    [{ num := 3, den := 1 }, { num := -3, den := 1 }, { num := -13, den := 1 }, { num := -3, den := 1 }, { num := 0, den := 1 }],
    [{ num := 3, den := 1 }, { num := 5, den := 1 }, { num := 15, den := 1 }, { num := -3, den := 1 }, { num := 0, den := 1 }],
    [{ num := -4, den := 1 }, { num := 2, den := 1 }, { num := 2, den := 1 }, { num := -4, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := -1, den := 1 }, { num := -1, den := 1 }, { num := 7, den := 1 }, { num := 0, den := 1 }]
  ]
  PInv := [
    [{ num := 0, den := 1 }, { num := 5, den := 48 }, { num := 5, den := 48 }, { num := -1, den := 12 }, { num := 1, den := 24 }],
    [{ num := 0, den := 1 }, { num := 2, den := 5 }, { num := 3, den := 10 }, { num := 7, den := 10 }, { num := 7, den := 10 }],
    [{ num := 0, den := 1 }, { num := -3, den := 20 }, { num := -1, den := 20 }, { num := -1, den := 5 }, { num := -1, den := 5 }],
    [{ num := 0, den := 1 }, { num := 1, den := 48 }, { num := 1, den := 48 }, { num := 1, den := 12 }, { num := 5, den := 24 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  words := [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1]]
  blocks := [v1FullCert_blk0, v1FullCert_blk1]

private def b214FullCert_blk0 : BlockPolytopeData 5 where
  offset := 0
  dim := 1
  K := 1
  B0 := [
    [{ num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := -1, den := 2 }, { num := 1, den := 2 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def b214FullCert_blk1 : BlockPolytopeData 5 where
  offset := 1
  dim := 2
  K := 2
  B0 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }, { num := -1, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0, 1]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 2 }, { num := 1, den := 2 }⟩],
      [⟨{ num := 1, den := 2 }, { num := -1, den := 2 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def b214FullCert_blk2 : BlockPolytopeData 5 where
  offset := 3
  dim := 2
  K := 3
  B0 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := 1, den := 2 }⟩],
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := 1, den := 2 }⟩]
  ]
  pivIndices := [0, 1]
  vSubInv := [
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := -1, den := 2 }, { num := 1, den := 2 }⟩, ⟨{ num := 1, den := 2 }, { num := -1, den := 2 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3, den := 2 }, { num := -1, den := 2 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 2 }, { num := 1, den := 2 }⟩]
    ],
    [
      [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3, den := 2 }, { num := -1, den := 2 }⟩],
      [⟨{ num := -1, den := 2 }, { num := 1, den := 2 }⟩, ⟨{ num := 3, den := 2 }, { num := -1, den := 2 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

def b214FullCert : MultiBlockJSRData 5 where
  dimFull := 5
  L := 1
  lam := ⟨{ num := 1, den := 2 }, { num := 1, den := 2 }⟩
  M0 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }]
  ]
  M1 := [
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := -1, den := 1 }, { num := -1, den := 1 }, { num := -2, den := 1 }, { num := -2, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 2, den := 1 }, { num := 2, den := 1 }, { num := 2, den := 1 }]
  ]
  P := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := -1, den := 1 }, { num := 1, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }]
  ]
  PInv := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  words := [[0], [1]]
  blocks := [b214FullCert_blk0, b214FullCert_blk1, b214FullCert_blk2]

private def m2Mul3FullCert_blk0 : BlockPolytopeData 1 where
  offset := 0
  dim := 1
  K := 1
  B0 := [
    [{ num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def m2Mul3FullCert_blk1 : BlockPolytopeData 1 where
  offset := 1
  dim := 1
  K := 1
  B0 := [
    [{ num := 0, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def m2Mul3FullCert_blk2 : BlockPolytopeData 1 where
  offset := 2
  dim := 4
  K := 4
  B0 := [
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 9, den := 1 }, { num := 0, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 9, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 3, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0, 1, 2, 3]
  vSubInv := [
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 27 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 3 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 1, den := 9 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def m2Mul3FullCert_blk3 : BlockPolytopeData 1 where
  offset := 6
  dim := 1
  K := 1
  B0 := [
    [{ num := 0, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def m2Mul3FullCert_blk4 : BlockPolytopeData 1 where
  offset := 7
  dim := 1
  K := 1
  B0 := [
    [{ num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 1, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 81 }, { num := 0, den := 1 }⟩]
    ]
  ]

def m2Mul3FullCert : MultiBlockJSRData 1 where
  dimFull := 8
  L := 4
  lam := ⟨{ num := 81, den := 1 }, { num := 0, den := 1 }⟩
  M0 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -3, den := 1 }, { num := -3, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -3, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -3, den := 1 }, { num := 6, den := 1 }, { num := 9, den := 2 }, { num := -1, den := 2 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 3, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 3, den := 2 }, { num := -1, den := 2 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 3, den := 1 }, { num := -3, den := 1 }, { num := -1, den := 2 }, { num := 1, den := 2 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -3, den := 2 }, { num := 3, den := 2 }]
  ]
  M1 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 3, den := 1 }, { num := 3, den := 1 }, { num := -6, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 3, den := 1 }, { num := 0, den := 1 }, { num := 3, den := 1 }],
    [{ num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -3, den := 1 }, { num := -6, den := 1 }, { num := -15, den := 2 }, { num := 15, den := 2 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := -2, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 3, den := 1 }, { num := -3, den := 2 }, { num := 9, den := 2 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 3, den := 2 }, { num := -3, den := 2 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 3, den := 1 }, { num := -3, den := 1 }, { num := 9, den := 2 }, { num := -9, den := 2 }]
  ]
  P := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -6, den := 1 }, { num := 1, den := 1 }],
    [{ num := 3, den := 1 }, { num := 3, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -2592, den := 1 }, { num := 0, den := 1 }, { num := 8, den := 1 }, { num := 0, den := 1 }],
    [{ num := 3, den := 1 }, { num := -1, den := 1 }, { num := -144, den := 1 }, { num := 1296, den := 1 }, { num := 1296, den := 1 }, { num := -432, den := 1 }, { num := -4, den := 1 }, { num := 0, den := 1 }],
    [{ num := -6, den := 1 }, { num := -3, den := 1 }, { num := 0, den := 1 }, { num := -864, den := 1 }, { num := 2592, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 36, den := 1 }, { num := -108, den := 1 }, { num := -972, den := 1 }, { num := 324, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 108, den := 1 }, { num := -324, den := 1 }, { num := -324, den := 1 }, { num := 108, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }]
  ]
  PInv := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 288 }, { num := 0, den := 1 }, { num := 1, den := 288 }, { num := 1, den := 72 }, { num := 0, den := 1 }, { num := 1, den := 72 }],
    [{ num := 0, den := 1 }, { num := 1, den := 2592 }, { num := 1, den := 648 }, { num := 1, den := 2592 }, { num := 1, den := 648 }, { num := 13, den := 2592 }, { num := 1, den := 648 }, { num := 1, den := 648 }],
    [{ num := 0, den := 1 }, { num := 1, den := 7776 }, { num := 1, den := 1944 }, { num := 1, den := 1944 }, { num := 13, den := 7776 }, { num := 1, den := 1944 }, { num := 1, den := 1944 }, { num := 1, den := 1944 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 864 }, { num := 1, den := 864 }, { num := 1, den := 216 }, { num := 1, den := 864 }, { num := 1, den := 216 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 6 }, { num := 1, den := 6 }, { num := 1, den := 6 }, { num := 1, den := 6 }, { num := 1, den := 6 }, { num := 1, den := 6 }, { num := 1, den := 6 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  words := [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1]]
  blocks := [m2Mul3FullCert_blk0, m2Mul3FullCert_blk1, m2Mul3FullCert_blk2, m2Mul3FullCert_blk3, m2Mul3FullCert_blk4]

private def m2AddC2FullCert_blk0 : BlockPolytopeData 17 where
  offset := 0
  dim := 1
  K := 1
  B0 := [
    [{ num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := -1, den := 8 }, { num := 1, den := 8 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def m2AddC2FullCert_blk1 : BlockPolytopeData 17 where
  offset := 1
  dim := 1
  K := 1
  B0 := [
    [{ num := 0, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def m2AddC2FullCert_blk2 : BlockPolytopeData 17 where
  offset := 2
  dim := 1
  K := 1
  B0 := [
    [{ num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 1, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := -1, den := 8 }, { num := 1, den := 8 }⟩]
    ],
    [
      [⟨{ num := -1, den := 8 }, { num := 1, den := 8 }⟩]
    ]
  ]

private def m2AddC2FullCert_blk3 : BlockPolytopeData 17 where
  offset := 3
  dim := 3
  K := 4
  B0 := [
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := -1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := -1, den := 1 }, { num := 1, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 1, den := 8 }, { num := -1, den := 8 }⟩, ⟨{ num := 1, den := 8 }, { num := -1, den := 8 }⟩, ⟨{ num := 1, den := 8 }, { num := -1, den := 8 }⟩]
  ]
  pivIndices := [0, 1, 2]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := -1, den := 8 }, { num := 1, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 8 }, { num := 1, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 9, den := 32 }, { num := -1, den := 32 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 8 }, { num := 1, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 8 }, { num := 1, den := 8 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 9, den := 32 }, { num := -1, den := 32 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def m2AddC2FullCert_blk4 : BlockPolytopeData 17 where
  offset := 6
  dim := 2
  K := 3
  B0 := [
    [{ num := 0, den := 1 }, { num := 4, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }, { num := 4, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 8 }, { num := 1, den := 8 }⟩],
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 8 }, { num := 1, den := 8 }⟩]
  ]
  pivIndices := [0, 1]
  vSubInv := [
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := -1, den := 2 }, { num := 1, den := 2 }⟩, ⟨{ num := 1, den := 2 }, { num := -1, den := 2 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -13, den := 32 }, { num := 5, den := 32 }⟩, ⟨{ num := 49, den := 32 }, { num := -9, den := 32 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := -13, den := 32 }, { num := 5, den := 32 }⟩, ⟨{ num := 49, den := 32 }, { num := -9, den := 32 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

def m2AddC2FullCert : MultiBlockJSRData 17 where
  dimFull := 8
  L := 1
  lam := ⟨{ num := 1, den := 2 }, { num := 1, den := 2 }⟩
  M0 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -8, den := 1 }, { num := 0, den := 1 }, { num := -4, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 7, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 4, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  M1 := [
    [{ num := 0, den := 1 }, { num := 8, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 8, den := 1 }, { num := 32, den := 1 }, { num := 28, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 4, den := 1 }, { num := 4, den := 1 }, { num := -3, den := 1 }, { num := 8, den := 1 }, { num := 24, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 4, den := 1 }, { num := 4, den := 1 }, { num := 5, den := 1 }, { num := 8, den := 1 }, { num := 23, den := 1 }],
    [{ num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := -3, den := 1 }, { num := 0, den := 1 }, { num := 4, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 2, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 5, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := -1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := -4, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := -1, den := 1 }]
  ]
  P := [
    [{ num := 8, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -4, den := 1 }, { num := -4, den := 1 }, { num := 4, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }, { num := -1, den := 1 }, { num := -5, den := 1 }, { num := 3, den := 1 }, { num := -3, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 1, den := 1 }, { num := -1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := -2, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := -4, den := 1 }, { num := 6, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := -1, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }]
  ]
  PInv := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 2 }, { num := 1, den := 2 }, { num := -1, den := 2 }, { num := 1, den := 1 }, { num := 3, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 2 }, { num := 1, den := 2 }, { num := -1, den := 2 }, { num := 1, den := 2 }, { num := 2, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 2 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 4, den := 1 }, { num := 4, den := 1 }, { num := 4, den := 1 }, { num := 4, den := 1 }, { num := 20, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 5, den := 1 }, { num := 9, den := 1 }]
  ]
  words := [[0], [1]]
  blocks := [m2AddC2FullCert_blk0, m2AddC2FullCert_blk1, m2AddC2FullCert_blk2, m2AddC2FullCert_blk3, m2AddC2FullCert_blk4]

private def rhoAbA2FullCert_blk0 : BlockPolytopeData 5 where
  offset := 0
  dim := 1
  K := 1
  B0 := [
    [{ num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := -1, den := 2 }, { num := 1, den := 2 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def rhoAbA2FullCert_blk1 : BlockPolytopeData 5 where
  offset := 1
  dim := 2
  K := 3
  B0 := [
    [{ num := -1, den := 1 }, { num := -1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 1, den := 2 }, { num := -1, den := 2 }⟩, ⟨{ num := -1, den := 2 }, { num := 1, den := 2 }⟩]
  ]
  pivIndices := [0, 1]
  vSubInv := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 1, den := 2 }, { num := -1, den := 2 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 3, den := 2 }, { num := -1, den := 2 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ],
    [
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 2 }, { num := 1, den := 2 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := -1, den := 2 }, { num := 1, den := 2 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
    ]
  ]

private def rhoAbA2FullCert_blk2 : BlockPolytopeData 5 where
  offset := 3
  dim := 2
  K := 2
  B0 := [
    [{ num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  B1 := [
    [{ num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  verts := [
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 2 }, { num := 1, den := 2 }⟩],
    [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩]
  ]
  pivIndices := [0, 1]
  vSubInv := [
    [⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩],
    [⟨{ num := -1, den := 2 }, { num := 1, den := 2 }⟩, ⟨{ num := 1, den := 2 }, { num := -1, den := 2 }⟩]
  ]
  witnesses := [
    [
      [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 3, den := 2 }, { num := -1, den := 2 }⟩, ⟨{ num := -3, den := 2 }, { num := 1, den := 2 }⟩]
    ],
    [
      [⟨{ num := 1, den := 1 }, { num := 0, den := 1 }⟩, ⟨{ num := 0, den := 1 }, { num := 0, den := 1 }⟩],
      [⟨{ num := 3, den := 2 }, { num := -1, den := 2 }⟩, ⟨{ num := -3, den := 2 }, { num := 1, den := 2 }⟩]
    ]
  ]

def rhoAbA2FullCert : MultiBlockJSRData 5 where
  dimFull := 5
  L := 1
  lam := ⟨{ num := 1, den := 2 }, { num := 1, den := 2 }⟩
  M0 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := -1, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 2, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }]
  ]
  M1 := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  P := [
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := -2, den := 1 }, { num := 1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 2, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := -2, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }],
    [{ num := -1, den := 1 }, { num := 1, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }]
  ]
  PInv := [
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -2, den := 1 }, { num := 3, den := 1 }, { num := -1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 0, den := 1 }],
    [{ num := 0, den := 1 }, { num := 0, den := 1 }, { num := -1, den := 1 }, { num := 2, den := 1 }, { num := 0, den := 1 }],
    [{ num := 1, den := 1 }, { num := 0, den := 1 }, { num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }],
    [{ num := 0, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }, { num := 1, den := 1 }]
  ]
  words := [[0], [1]]
  blocks := [rhoAbA2FullCert_blk0, rhoAbA2FullCert_blk1, rhoAbA2FullCert_blk2]

end MetaSeqFormal.PolytopeCertsCD
