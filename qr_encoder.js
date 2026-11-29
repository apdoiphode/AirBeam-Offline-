// AirBeam Pure-JS ISO/IEC 18004 QR Encoder (100% Offline, Versions 1..15, EC Level L)
const AirBeamQR = (() => {
  const SPEC = {
    1:  [26,   7, 1, 19, 0, 0],
    2:  [44,  10, 1, 34, 0, 0],
    3:  [70,  15, 1, 55, 0, 0],
    4:  [100, 20, 1, 80, 0, 0],
    5:  [134, 26, 1, 108, 0, 0],
    6:  [172, 18, 2, 68, 0, 0],
    7:  [196, 20, 2, 78, 0, 0],
    8:  [242, 24, 2, 97, 0, 0],
    9:  [292, 30, 2, 116, 0, 0],
    10: [346, 18, 2, 68, 2, 69],
    11: [404, 20, 4, 81, 0, 0],
    12: [466, 24, 2, 92, 2, 93],
    13: [532, 26, 4, 107, 0, 0],
    14: [581, 30, 3, 115, 1, 116],
    15: [655, 22, 5, 87, 1, 88]
  };

  const ALIGN = {
    1: [], 2: [6,18], 3: [6,22], 4: [6,26], 5: [6,30],
    6: [6,34], 7: [6,22,38], 8: [6,24,42], 9: [6,26,46],
    10: [6,28,50], 11: [6,30,54], 12: [6,32,58], 13: [6,34,62],
    14: [6,26,46,66], 15: [6,26,48,70]
  };

  const GF_EXP = new Uint8Array(512);
  const GF_LOG = new Uint8Array(256);
  let x = 1;
  for (let i = 0; i < 255; i++) {
    GF_EXP[i] = x;
    GF_LOG[x] = i;
    x <<= 1;
    if (x & 0x100) x ^= 0x11d;
  }
  for (let i = 255; i < 512; i++) GF_EXP[i] = GF_EXP[i - 255];

  function gfMul(a, b) {
    return (a === 0 || b === 0) ? 0 : GF_EXP[GF_LOG[a] + GF_LOG[b]];
  }

  function rsGenPoly(deg) {
    let poly = [1];
    for (let i = 0; i < deg; i++) {
      const next = new Array(poly.length + 1).fill(0);
      const factor = GF_EXP[i];
      for (let j = 0; j < poly.length; j++) {
        next[j] ^= poly[j];
        next[j + 1] ^= gfMul(poly[j], factor);
      }
      poly = next;
    }
    return poly;
  }

  function rsEncode(data, ecLen) {
    const gen = rsGenPoly(ecLen);
    const res = new Array(data.length + ecLen).fill(0);
    for (let i = 0; i < data.length; i++) res[i] = data[i];
    for (let i = 0; i < data.length; i++) {
      const coef = res[i];
      if (coef !== 0) {
        for (let j = 1; j < gen.length; j++) {
          res[i + j] ^= gfMul(gen[j], coef);
        }
      }
    }
    return res.slice(data.length);
  }

  function getFormatBits(ecBits, mask) {
    const data = (ecBits << 3) | mask;
    let rem = data << 10;
    for (let i = 14; i >= 10; i--) {
      if (rem & (1 << i)) rem ^= (0x537 << (i - 10));
    }
    return ((data << 10) | rem) ^ 0x5412;
  }

  function getVersionBits(ver) {
    let rem = ver << 12;
    for (let i = 17; i >= 12; i--) {
      if (rem & (1 << i)) rem ^= (0x1f25 << (i - 12));
    }
    return (ver << 12) | rem;
  }

  function encode(text) {
    const dataBytes = new TextEncoder().encode(text);
    const n = dataBytes.length;
    let ver = 0;
    for (let v = 1; v <= 15; v++) {
      const [, , g1b, g1d, g2b, g2d] = SPEC[v];
      const capCw = g1b * g1d + g2b * g2d;
      const countBits = v <= 9 ? 8 : 16;
      if (4 + countBits + n * 8 <= capCw * 8) { ver = v; break; }
    }
    if (!ver) throw new Error("Chunk size exceeds QR v15 capacity");

    const [, ecLen, g1b, g1d, g2b, g2d] = SPEC[ver];
    const capCw = g1b * g1d + g2b * g2d;
    const countBits = ver <= 9 ? 8 : 16;

    const bits = [];
    const pushBits = (val, len) => {
      for (let i = len - 1; i >= 0; i--) bits.push((val >> i) & 1);
    };

    pushBits(0b0100, 4);
    pushBits(n, countBits);
    for (let i = 0; i < n; i++) pushBits(dataBytes[i], 8);

    const rem = capCw * 8 - bits.length;
    pushBits(0, Math.min(4, rem));
    while (bits.length % 8 !== 0) bits.push(0);

    const cws = [];
    for (let i = 0; i < bits.length; i += 8) {
      let v = 0;
      for (let j = 0; j < 8; j++) v = (v << 1) | bits[i + j];
      cws.push(v);
    }
    const pad = [0xEC, 0x11];
    let pi = 0;
    while (cws.length < capCw) cws.push(pad[(pi++) & 1]);

    const blocks = [], ecBlocks = [];
    let off = 0;
    for (let i = 0; i < g1b; i++) {
      const blk = cws.slice(off, off + g1d);
      blocks.push(blk);
      ecBlocks.push(rsEncode(blk, ecLen));
      off += g1d;
    }
    for (let i = 0; i < g2b; i++) {
      const blk = cws.slice(off, off + g2d);
      blocks.push(blk);
      ecBlocks.push(rsEncode(blk, ecLen));
      off += g2d;
    }

    const finalCws = [];
    const maxD = Math.max(g1d, g2d);
    for (let i = 0; i < maxD; i++) {
      for (const blk of blocks) if (i < blk.length) finalCws.push(blk[i]);
    }
    for (let i = 0; i < ecLen; i++) {
      for (const eblk of ecBlocks) finalCws.push(eblk[i]);
    }

    const size = ver * 4 + 17;
    const mat = Array.from({ length: size }, () => new Uint8Array(size));
    const isFunc = Array.from({ length: size }, () => new Uint8Array(size));

    const setFunc = (r, c, val) => {
      if (r >= 0 && r < size && c >= 0 && c < size) {
        mat[r][c] = val ? 1 : 0;
        isFunc[r][c] = 1;
      }
    };

    const drawFinder = (r0, c0) => {
      for (let dr = -1; dr <= 7; dr++) {
        for (let dc = -1; dc <= 7; dc++) {
          const r = r0 + dr, c = c0 + dc;
          if (r >= 0 && r < size && c >= 0 && c < size) {
            const inOut = dr >= 0 && dr <= 6 && dc >= 0 && dc <= 6;
            const onBdr = dr === 0 || dr === 6 || dc === 0 || dc === 6;
            const inCtr = dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4;
            setFunc(r, c, inOut && (onBdr || inCtr));
          }
        }
      }
    };

    drawFinder(0, 0);
    drawFinder(0, size - 7);
    drawFinder(size - 7, 0);

    for (const r0 of ALIGN[ver]) {
      for (const c0 of ALIGN[ver]) {
        if (isFunc[r0][c0]) continue;
        for (let dr = -2; dr <= 2; dr++) {
          for (let dc = -2; dc <= 2; dc++) {
            setFunc(r0 + dr, c0 + dc, Math.max(Math.abs(dr), Math.abs(dc)) !== 1);
          }
        }
      }
    }

    for (let i = 8; i < size - 8; i++) {
      if (!isFunc[6][i]) setFunc(6, i, i % 2 === 0);
      if (!isFunc[i][6]) setFunc(i, 6, i % 2 === 0);
    }

    for (let i = 0; i < 9; i++) {
      if (!isFunc[8][i]) setFunc(8, i, 0);
      if (!isFunc[i][8]) setFunc(i, 8, 0);
    }
    for (let i = 0; i < 8; i++) {
      if (!isFunc[8][size - 1 - i]) setFunc(8, size - 1 - i, 0);
      if (!isFunc[size - 1 - i][8]) setFunc(size - 1 - i, 8, 0);
    }
    setFunc(size - 8, 8, 1);

    if (ver >= 7) {
      const vbits = getVersionBits(ver);
      for (let i = 0; i < 18; i++) {
        const bit = (vbits >> i) & 1;
        const r = Math.floor(i / 3);
        const c = size - 11 + (i % 3);
        setFunc(r, c, bit);
        setFunc(c, r, bit);
      }
    }

    const mask = 0;
    const bitStream = [];
    for (const cw of finalCws) {
      for (let b = 7; b >= 0; b--) bitStream.push((cw >> b) & 1);
    }

    let bi = 0, up = true;
    for (let col = size - 1; col > 0; col -= 2) {
      if (col === 6) col--;
      for (let step = 0; step < size; step++) {
        const r = up ? (size - 1 - step) : step;
        for (const dc of [0, -1]) {
          const c = col + dc;
          if (!isFunc[r][c]) {
            let bit = bi < bitStream.length ? bitStream[bi++] : 0;
            if ((r + c) % 2 === 0) bit ^= 1;
            mat[r][c] = bit;
          }
        }
      }
      up = !up;
    }

    const fbits = getFormatBits(0b01, mask);
    for (let i = 0; i < 15; i++) {
      const bit = (fbits >> (14 - i)) & 1;
      if (i < 6) mat[8][i] = bit;
      else if (i === 6) mat[8][7] = bit;
      else if (i === 7) mat[8][8] = bit;
      else if (i === 8) mat[7][8] = bit;
      else mat[14 - i][8] = bit;

      if (i < 7) mat[size - 1 - i][8] = bit;
      else mat[8][size - 15 + i] = bit;
    }

    return mat;
  }

  function drawToCanvas(canvas, text, quietZone = 4) {
    const mat = encode(text);
    const s = mat.length;
    const total = s + quietZone * 2;
    const ctx = canvas.getContext('2d');
    const pxSize = canvas.width;
    const cell = pxSize / total;

    ctx.fillStyle = '#ffffff';
    ctx.fillRect(0, 0, pxSize, pxSize);
    ctx.fillStyle = '#000000';
    for (let r = 0; r < s; r++) {
      for (let c = 0; c < s; c++) {
        if (mat[r][c]) {
          ctx.fillRect(
            Math.floor((c + quietZone) * cell),
            Math.floor((r + quietZone) * cell),
            Math.ceil(cell),
            Math.ceil(cell)
          );
        }
      }
    }
    return s;
  }

  return { encode, drawToCanvas };
})();
