# Synthetic regression card (G4): different registers, order and limb bases from lessThanBit.
# Words assembled once with cardgen.encode/encode_ldp and pasted as literals; check() decodes them.
# No pinned image: generate with --synthetic (header says SYNTHETIC, not citable).
name = "SynthCard"
words = [0xa9411885, 0xa9403c67, 0x8a0700b0, 0xaa0f00d1, 0xcb110205, 0x8a300226, 0x8b86fca7, 0xaa2500ef, 0xaa0601e8, 0xd37ffd00, 0xd65f03c0]
effects = [('ldp', 5, 6, 'q0', 'q1'), ('ldp', 7, 15, 'p0', 'p1'), ('and', 16, 5, 7), ('orr', 17, 6, 15), ('sub', 5, 16, 17), ('bic', 6, 17, 16), ('addasr', 7, 5, 6, 63), ('orn', 15, 7, 5), ('orr', 8, 15, 6), ('lsr', 0, 8, 63), ('ret',)]
limbs = {'p0': (3, 0), 'p1': (3, 8), 'q0': (4, 16), 'q1': (4, 24)}
tracked = [0, 5, 6, 7, 8, 15, 16, 17, 30]
