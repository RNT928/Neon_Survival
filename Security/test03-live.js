const { io } = require('socket.io-client');
const socket = io('http://localhost:3000');
let ok = 0, denied = 0;

socket.on('connect', () => {
    for (let i = 0; i < 300; i++) {
        socket.emit('ping:c', Date.now(), (res) => {
            if (res && res.ok) ok++; else denied++;
        });
    }
    setTimeout(() => {
        console.log({ ok, denied, stillConnected: socket.connected });
        process.exit(0);
    }, 1500);
});